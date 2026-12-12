import SkipsLean.Residual.DepthAttentionPosRMSDim
import SkipsLean.Residual.DepthTransformerRMS
import SkipsLean.Dimension.UpperBoundTransformerPos
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Residual networks of attention blocks with a position kernel and MLP blocks, pre-RMSNorm

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2: "In Lemma A.27 and in Theorem 4.7, let the attention blocks have
rotary embeddings, on sequences of at least three tokens, without biases, in any order with the
MLP blocks allowed there. Then both statements hold with `s` counting `d_h² + c_R` for every
head". Its proof (Section 6 of the note): the proof of Lemma A.27 of the skips paper, where the
inputs with equal tokens give every token the output `x C_i` of head `i` "whatever its scores
are", so that Lemma B.3 applies to the hidden units as there; the terms of the units then vanish
at every input, and Step 2 of the note applies to the heads of all blocks.

Here, under pre-RMSNorm with `ε > 0`, for `Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b`
(`Network/TransformerPos.lean`): `L` blocks, block `ℓ` with the heads `H ℓ` of width `dh ℓ` and
the hidden units `hid ℓ` (an attention block if `hid ℓ` is empty, an MLP block if `H ℓ` is
empty; for a block without heads `dh ℓ` is any nonempty type), a matrix `R ℓ` for every block,
and a token `t` that sees itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and
`K ℓ t s₂ = R ℓ * R ℓ`. Stated for every activation that satisfies the conclusion of Lemma B.3
with `s = 0` (`UnitsRigid`) for the hidden units of all blocks together. The conditions on `θ`
are those of the two kinds of block, on the two parts of the parameters:
`SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R` and `SmallWritesGenericRMS θ.sumSnd`.

* `smallWritesLimitNorm_eq_zero_attentionPosMlp_rmsNorm`: the flat directions of `J_0`;
* `eventually_funDim_smallWrites_attentionPosMlp_rmsNorm`:
  `fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` for all small `τ ≠ 0`;
* `ae_smallWritesGeneric_attentionPosMlp_rmsNorm`: the conditions at generic parameters;
* `ae_funDim_attentionPosMlp_residual_rmsNorm`: the value at almost every parameter, and
  `…_ge_add`: the gain of at least `L d(d−1)/2` for blocks of total width `H d_h + d_hidden ≥ d`;
* the named kinds: with tanh blocks, with GELU blocks, and rotary embeddings with the standard
  angles together with GELU blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ} {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)


/-! ### Helpers: derivatives of matrix curves at `0` -/

/-- Helper (as `hasDerivAt_line_dtr` of `Residual/DepthTransformerRMS.lean`): a line
`τ ↦ M + τ N` of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_tpr {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_mul_dtr`): the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_tpr {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper (as `hasDerivAt_vecMul_dtr`): a row vector times a matrix curve, `τ ↦ u M(τ)`, has
the derivative `u M'`. -/
private theorem hasDerivAt_vecMul_tpr {m n : Type*} [Fintype m] [Fintype n] (u : m → ℝ)
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} (hM : HasDerivAt M M' 0) :
    HasDerivAt (fun τ => u ᵥ* M τ) (u ᵥ* M') 0 := by
  refine hasDerivAt_pi.2 fun j => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM k) j).const_mul (u k)
  exact h

omit [DecidableEq d] in
/-- Helper (as `hasDerivAt_blockCurve_dtr`): for a map `f` differentiable at `n R`, the curve
`τ ↦ f(n (R + τ R')) (W + τ W')` has at `τ = 0` the derivative `D f(n R)(n R') W + f(n R) W'`
(chain rule and product rule). -/
private theorem hasDerivAt_blockCurve_tpr {r w : Type*} [Fintype r] [Fintype w]
    (f : Matrix T r ℝ → Matrix T w ℝ) (n : Matrix T d ℝ) (R R' : Matrix d r ℝ)
    (W W' : Matrix w d ℝ) (hf : DifferentiableAt ℝ f (n * R)) :
    HasDerivAt (fun τ : ℝ => f (n * (R + τ • R')) * (W + τ • W'))
      (fderiv ℝ f (n * R) (n * R') * W + f (n * R) * W') 0 := by
  -- the line `τ ↦ n (R + τ R')` has the derivative `n R'`
  have hl : HasDerivAt (fun τ : ℝ => n * (R + τ • R')) (n * R') 0 :=
    (hasDerivAt_mul_tpr (hasDerivAt_const (0 : ℝ) n) (hasDerivAt_line_tpr R R')).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f`
  have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  have hc' : HasDerivAt (fun τ : ℝ => f (n * (R + τ • R'))) (fderiv ℝ f (n * R) (n * R')) 0 :=
    hc
  -- the product rule with the write
  have h := hasDerivAt_mul_tpr hc' (hasDerivAt_line_tpr W W')
  exact h.congr_deriv (by simp only [zero_smul, add_zero])

omit [DecidableEq d] in
/-- Helper (as `blockTerm_sum_dtr`, `f_sum_mul` differentiated along the reads and the writes):
in a network of `A.sum B`, the derivative of block `ℓ` along `(R', W')` is the derivative of
block `ℓ` of `A` along the columns and rows of `A`, plus that of block `ℓ` of `B` along those of
`B`. -/
private theorem blockTerm_sum_tpr (A B : Arch T d L) (ℓ : Fin L) (hA : Differentiable ℝ (A.f ℓ))
    (hB : Differentiable ℝ (B.f ℓ)) (n : Matrix T d ℝ) (R R' : Matrix d (A.r ℓ ⊕ B.r ℓ) ℝ)
    (W W' : Matrix (A.w ℓ ⊕ B.w ℓ) d ℝ) :
    fderiv ℝ ((A.sum B).f ℓ) (n * R) (n * R') * W + (A.sum B).f ℓ (n * R) * W'
      = (fderiv ℝ (A.f ℓ) (n * R.submatrix id Sum.inl) (n * R'.submatrix id Sum.inl)
            * W.submatrix Sum.inl id
          + A.f ℓ (n * R.submatrix id Sum.inl) * W'.submatrix Sum.inl id)
        + (fderiv ℝ (B.f ℓ) (n * R.submatrix id Sum.inr) (n * R'.submatrix id Sum.inr)
            * W.submatrix Sum.inr id
          + B.f ℓ (n * R.submatrix id Sum.inr) * W'.submatrix Sum.inr id) := by
  -- the three curves `τ ↦ f(n (R + τ R')) (W + τ W')` and their derivatives at `0`
  have hS := hasDerivAt_blockCurve_tpr ((A.sum B).f ℓ) n R R' W W'
    (differentiable_f_sum hA hB _)
  have hA' := hasDerivAt_blockCurve_tpr (A.f ℓ) n (R.submatrix id Sum.inl)
    (R'.submatrix id Sum.inl) (W.submatrix Sum.inl id) (W'.submatrix Sum.inl id) (hA _)
  have hB' := hasDerivAt_blockCurve_tpr (B.f ℓ) n (R.submatrix id Sum.inr)
    (R'.submatrix id Sum.inr) (W.submatrix Sum.inr id) (W'.submatrix Sum.inr id) (hB _)
  -- along the curve, the block of the sum is the sum of the two blocks (`f_sum_mul`)
  have e : (fun τ : ℝ => (A.sum B).f ℓ (n * (R + τ • R')) * (W + τ • W'))
      = fun τ => A.f ℓ (n * (R.submatrix id Sum.inl + τ • R'.submatrix id Sum.inl))
            * (W.submatrix Sum.inl id + τ • W'.submatrix Sum.inl id)
          + B.f ℓ (n * (R.submatrix id Sum.inr + τ • R'.submatrix id Sum.inr))
            * (W.submatrix Sum.inr id + τ • W'.submatrix Sum.inr id) := by
    funext τ
    rw [f_sum_mul]
    rfl
  rw [e] at hS
  exact hS.unique (hA'.add hB')

/-! ### Helpers: the blocks on a state whose rows are all equal -/

/-- Helper (as `attnWeights_sum_dtr`): row `t` of the weights sums to `1` when token `t` sees
some token (the denominator is positive). -/
private theorem attnWeights_sum_tpr (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
    ∑ s, attnWeights sees Z t s = 1 := by
  obtain ⟨s, hs⟩ := ht
  have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    refine Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · simp only [hs, ite_true]
      exact Real.exp_pos _
  have h1 : ∀ s, attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h1, ← Finset.sum_div]
  exact div_self hS.ne'

omit [DecidableEq d] in
/-- Helper (as `row_const_dtr`): if row `t` of `P` sums to `1`, row `t` of `P n C`, for the state
`n` whose rows all equal `u`, is `u C`. -/
private theorem row_const_tpr {m : Type*} [Fintype m] (P : Matrix T T ℝ) (u : d → ℝ) (t : T)
    (hP : ∑ s, P t s = 1) (C : Matrix d m ℝ) :
    (P * Matrix.of (fun _ : T => u) * C) t = u ᵥ* C := by
  have h : (P * Matrix.of (fun _ : T => u)) t = u := by
    funext k
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, hP, one_mul]
  rw [Matrix.mul_apply_eq_vecMul, h]

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `attn_row_const_dtr`, with the kernel; (a) of the note, "every head gives it the
value of the common row"): on the state `n` whose rows all equal `u`, row `t` of the output of
block `ℓ` of `Arch.attentionPos` is `u ∑_i W_{V,i} W_{O,i}`, whatever the kernel, the bias and
the scores, when token `t` sees some token. -/
private theorem attnPos_row_const_tpr (χ : Matrix T d ℝ → Matrix T d ℝ) (u : d → ℝ) (t : T)
    (ht : ∃ s, sees t s) (ℓ : Fin L) (R : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ)
    (W : Matrix (H ℓ × dh ℓ) d ℝ) :
    ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
        (Matrix.of (fun _ : T => u) * R) * W) t
      = u ᵥ* ∑ i, (R.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
          * W.submatrix (fun k : dh ℓ => (i, k)) id := by
  -- the sum over the heads of `P_i n W_{V,i} W_{O,i}`, with the weights of the kernel scores
  rw [f_attentionPos_mul, vecMul_sum]
  funext j
  simp only [attentionPosBlock, Matrix.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrFun (row_const_tpr _ u t (attnWeights_sum_tpr _ t ht) _) j

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `attn_dir_row_const_dtr`, with the kernel): on the state `n` whose rows all equal
`u`, row `t` of the derivative of block `ℓ` of `Arch.attentionPos` along the reads and the
writes is `u ∑_i (η_{V,i} W_{O,i} + W_{V,i} η_{O,i})`, linear in `u`, when token `t` sees some
token. -/
private theorem attnPos_dir_row_const_tpr (χ : Matrix T d ℝ → Matrix T d ℝ) (u : d → ℝ) (t : T)
    (ht : ∃ s, sees t s) (ℓ : Fin L) (R R' : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ)
    (W W' : Matrix (H ℓ × dh ℓ) d ℝ) :
    (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ)
          (Matrix.of (fun _ : T => u) * R) (Matrix.of (fun _ : T => u) * R') * W
        + (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
          (Matrix.of (fun _ : T => u) * R) * W') t
      = u ᵥ* ∑ i, ((R'.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
            * W.submatrix (fun k : dh ℓ => (i, k)) id
          + (R.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
            * W'.submatrix (fun k : dh ℓ => (i, k)) id) := by
  -- the block is differentiable (stated with its type, at the point)
  have hf0 := differentiable_f_attentionPos (d := d) sees χ H dh K b ℓ
  have hf1 : DifferentiableAt ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ)
      (Matrix.of (fun _ : T => u) * R) := hf0 _
  -- the curve `τ ↦ f_ℓ(n (R + τ R')) (W + τ W')` at `τ = 0`, row `t`
  have h1 := hasDerivAt_pi.1 (hasDerivAt_blockCurve_tpr
    ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) (Matrix.of (fun _ : T => u))
    R R' W W' hf1) t
  -- the same row is `u ∑_i (W_{V,i} + τ η_{V,i}) (W_{O,i} + τ η_{O,i})`
  have e : (fun τ : ℝ => ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
        (Matrix.of (fun _ : T => u) * (R + τ • R')) * (W + τ • W')) t)
      = fun τ => u ᵥ* ∑ i, ((R.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
            + τ • (R'.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))))
          * (W.submatrix (fun k : dh ℓ => (i, k)) id
            + τ • W'.submatrix (fun k : dh ℓ => (i, k)) id) := by
    funext τ
    exact attnPos_row_const_tpr K b χ u t ht ℓ (R + τ • R') (W + τ • W')
  have h2 := hasDerivAt_vecMul_tpr u (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_mul_tpr
      (hasDerivAt_line_tpr (R.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        (R'.submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))))
      (hasDerivAt_line_tpr (W.submatrix (fun k : dh ℓ => (i, k)) id)
        (W'.submatrix (fun k : dh ℓ => (i, k)) id)))
  rw [e] at h1
  refine h1.unique (h2.congr_deriv ?_)
  simp only [zero_smul, add_zero]

/-- Helper (as `fderiv_map_apply_dtr`): the derivative of `M ↦ σ(M)` (entrywise) at `P` along
`Q` has the entries `σ'(P_{t i}) Q_{t i}`. -/
private theorem fderiv_map_apply_tpr (hσ : ∀ z, HasDerivAt σ (σ' z) z) {m n : Type*} [Fintype m]
    [Fintype n] (P Q : Matrix m n ℝ) (t : m) (i : n) :
    fderiv ℝ (fun M : Matrix m n ℝ => M.map σ) P Q t i = σ' (P t i) * Q t i := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z).differentiableAt
  have hd : Differentiable ℝ (fun M : Matrix m n ℝ => M.map σ) :=
    differentiable_pi.2 fun t => differentiable_pi.2 fun i =>
      hσd.comp (differentiable_pi.1 (differentiable_pi.1 differentiable_id t) i)
  -- the chain rule along the line `τ ↦ P + τ Q`
  have hline : HasDerivAt (fun τ : ℝ => P + τ • Q) Q 0 := hasDerivAt_line_tpr P Q
  have h0 : P = P + (0 : ℝ) • Q := by rw [zero_smul, add_zero]
  have h1 := (hd P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) i
  -- the same derivative, entrywise: `τ ↦ σ(P_{t i} + τ Q_{t i})`
  have h3 : HasDerivAt (fun τ : ℝ => σ (P t i + τ * Q t i)) (σ' (P t i) * Q t i) 0 := by
    have hu : HasDerivAt (fun τ : ℝ => P t i + τ * Q t i) (Q t i) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Q t i)).const_add (P t i)
      rw [one_mul] at h
      exact h
    exact (hσ (P t i)).comp_of_eq (0 : ℝ) hu (by rw [zero_mul, add_zero])
  exact h2.unique h3

omit [Fintype d] [DecidableEq d] in
/-- Helper: the same for the map of block `ℓ` of an MLP network. -/
private theorem fderiv_f_mlp_apply_tpr (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L) (P Q : Matrix T (hid ℓ) ℝ) (t : T)
    (i : hid ℓ) :
    fderiv ℝ ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ) P Q t i = σ' (P t i) * Q t i :=
  fderiv_map_apply_tpr hσ P Q t i

omit [DecidableEq d] in
/-- Helper (as `mlp_dir_row_const_dtr`): on the state `n` whose rows all equal `u`, entry
`(t, j)` of the derivative of MLP block `ℓ` along the reads and the writes is
`∑_i (σ(u c_i) ψ_{a_i, j} + σ'(u c_i) (u ψ_{c_i}) a_{i, j})`. -/
private theorem mlp_dir_row_const_tpr (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (u : d → ℝ) (t : T) (ℓ : Fin L)
    (R R' : Matrix d (hid ℓ) ℝ) (W W' : Matrix (hid ℓ) d ℝ) (j : d) :
    (fderiv ℝ ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ) (Matrix.of (fun _ : T => u) * R)
          (Matrix.of (fun _ : T => u) * R') * W
        + (Arch.mlp (T := T) (d := d) σ χ hid).f ℓ (Matrix.of (fun _ : T => u) * R) * W') t j
      = ∑ i, (σ (u ⬝ᵥ Rᵀ i) * W' i j + σ' (u ⬝ᵥ Rᵀ i) * (u ⬝ᵥ R'ᵀ i) * W i j) := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_f_mlp_apply_tpr hσ]
  show σ' (u ⬝ᵥ Rᵀ i) * (u ⬝ᵥ R'ᵀ i) * W i j + σ (u ⬝ᵥ Rᵀ i) * W' i j = _
  ring

/-- Helper: `v ↦ v ⬝ w` is analytic (a linear form). -/
private theorem analyticOnNhd_dotProduct_tpr {n : Type*} [Fintype n] (w : n → ℝ) :
    AnalyticOnNhd ℝ (fun v : n → ℝ => v ⬝ᵥ w) Set.univ := by
  simp only [dotProduct]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) k).analyticOnNhd _).mul
      analyticOnNhd_const

omit [Fintype T] [DecidableEq d] in
/-- Helper: `N_ε(0) = 0`. -/
private theorem rmsNorm_zero_tpr : rmsNorm ε (0 : Matrix T d ℝ) = 0 := by
  ext t k
  simp [rmsNorm, rmsRow]

/-- **The flat directions of the limit `J_0` under pre-RMSNorm, attention blocks with a position
kernel and MLP blocks:** let token `t` see itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ =
R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the conditions of the two
kinds of block, a direction `η` with `J_0 η = 0` at every input has `η_E = E Y` and `η_D = −Y D`
with `Y` antisymmetric; in every block the reads and the writes of its heads are those of the
directions of the changes of basis inside the heads, with query and key matrices `Γ` that commute
with `R ℓ`, and the reads and the writes of its hidden units vanish. -/
theorem smallWritesLimitNorm_eq_zero_attentionPosMlp_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut)
    (hθa : SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericRMS θ.sumSnd)
    (η : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut)
    (hη : ∀ x, smallWritesLimitNorm (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) θ η x
      = 0) :
    ∃ (Y : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      Yᵀ = -Y ∧ (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * Y ∧ η.D = -(Y * θ.D)
        ∧ (∀ ℓ, η.sumFst.ofPos.read ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').read ℓ)
        ∧ (∀ ℓ, η.sumFst.ofPos.write ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').write ℓ)
        ∧ (∀ ℓ, η.sumSnd.read ℓ = 0) ∧ (∀ ℓ, η.sumSnd.write ℓ = 0) := by
  have : Nonempty T := ⟨t⟩
  have hσd : Differentiable ℝ σ := fun z => (hσ z).differentiableAt
  -- `E` and `D` of `θ` are those of `θ_A = θ.sumFst.ofPos`
  have hE : θ.E.rank = Fintype.card d := by
    have h := hθa.rank_E
    rw [Params.ofPos_E] at h
    exact h
  have hD : θ.D.rank = Fintype.card d := by
    have h := hθa.rank_D
    rw [Params.ofPos_D] at h
    exact h
  -- the blocks are analytic, hence `C¹`
  have hf : ∀ ℓ, ContDiff ℝ 1
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).f ℓ) := fun ℓ =>
    (analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ)
      (analyticOnNhd_f_mlp hσa ℓ)).contDiff
  -- Steps 1 to 3: the equation of the wide block at every `n = N_ε(x E)`
  obtain ⟨-, -, -, -, hF⟩ :=
    exists_antisymm_of_smallWritesLimitNorm_rmsNorm hε rfl hf θ hE hD η hη
  -- the wide block of the heads and the wide block of the hidden units, along `η`
  obtain ⟨GA, hGA⟩ : ∃ GA : Matrix T d ℝ → Matrix T d ℝ, GA = fun n =>
      ∑ ℓ, (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b).f ℓ)
          (n * θ.sumFst.read ℓ) (n * η.sumFst.read ℓ) * θ.sumFst.write ℓ
        + (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b).f ℓ
          (n * θ.sumFst.read ℓ) * η.sumFst.write ℓ) := ⟨_, rfl⟩
  obtain ⟨GM, hGM⟩ : ∃ GM : Matrix T d ℝ → Matrix T d ℝ, GM = fun n =>
      ∑ ℓ, (fderiv ℝ ((Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid).f ℓ)
          (n * θ.sumSnd.read ℓ) (n * η.sumSnd.read ℓ) * θ.sumSnd.write ℓ
        + (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid).f ℓ (n * θ.sumSnd.read ℓ)
          * η.sumSnd.write ℓ) := ⟨_, rfl⟩
  -- `f_sum_mul` and its derivative: the wide block of the sum is the sum of the two
  have hsplit : ∀ n : Matrix T d ℝ,
      ∑ ℓ, (fderiv ℝ
          ((Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).f ℓ)
          (n * θ.read ℓ) (n * η.read ℓ) * θ.write ℓ
        + (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).f ℓ
          (n * θ.read ℓ) * η.write ℓ) = GA n + GM n := by
    intro n
    simp only [hGA, hGM]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => blockTerm_sum_tpr
      (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
      (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) ℓ
      (differentiable_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ)
      (differentiable_f_mlp hσd ℓ) n (θ.read ℓ) (η.read ℓ) (θ.write ℓ) (η.write ℓ)
  -- the heads, on inputs with equal tokens ((a) of the note): on a state whose rows all equal
  -- `v`, row `t` of the wide block of the heads is `v Ψ`, `Ψ = ∑_{ℓ,i} (η_V W_O + W_V η_O)`,
  -- linear in `v`, whatever the kernel, the bias and the scores
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Matrix d d ℝ, Ψ = ∑ ℓ, ∑ i : H ℓ,
      (((η.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
          * (θ.sumFst.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id
        + ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
          * (η.sumFst.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id) := ⟨_, rfl⟩
  have hGA_row : ∀ (v : d → ℝ) (j : d), GA (Matrix.of fun _ => v) t j = (v ᵥ* Ψ) j := by
    intro v j
    simp only [hGA]
    rw [Matrix.sum_apply, hΨ, vecMul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ℓ _ => congrFun (attnPos_dir_row_const_tpr K b (rmsNorm ε) v
      t ⟨t, htt⟩ ℓ (θ.sumFst.read ℓ) (η.sumFst.read ℓ) (θ.sumFst.write ℓ)
      (η.sumFst.write ℓ)) j
  -- the hidden units: entry `(t, j)` is the sum over the units `(ℓ, i)` of all blocks
  have hGM_row : ∀ (v : d → ℝ) (j : d), GM (Matrix.of fun _ => v) t j
      = ∑ p : (Σ ℓ, hid ℓ), (σ (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * η.sumSnd.write p.1 p.2 j
        + σ' (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * (v ⬝ᵥ (η.sumSnd.read p.1)ᵀ p.2)
          * θ.sumSnd.write p.1 p.2 j) := by
    intro v j
    simp only [hGM]
    rw [Matrix.sum_apply, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun ℓ _ => mlp_dir_row_const_tpr hσ (rmsNorm ε) v t ℓ
      (θ.sumSnd.read ℓ) (η.sumSnd.read ℓ) (θ.sumSnd.write ℓ) (η.sumSnd.write ℓ) j
  -- the equation at every normalized state `n = N_ε(h)` whose rows all equal `v` (`x = h E⁺`)
  obtain ⟨Bi, hBi⟩ : ∃ Bi : Matrix d dIn ℝ, Bi * θ.E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.mp
      (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hE)
  have hrow : ∀ (h : Matrix T d ℝ) (v : d → ℝ), rmsNorm ε h = Matrix.of (fun _ => v) →
      ∀ j : d, (v ᵥ* Ψ) j + ∑ p : (Σ ℓ, hid ℓ), (σ (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2)
          * η.sumSnd.write p.1 p.2 j
        + σ' (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * (v ⬝ᵥ (η.sumSnd.read p.1)ᵀ p.2)
          * θ.sumSnd.write p.1 p.2 j) = 0 := by
    intro h v hv j
    have e := hF (h * Bi)
    rw [Matrix.mul_assoc h Bi θ.E, hBi, Matrix.mul_one, hv, hsplit] at e
    have e2 := congrFun (congrFun e t) j
    rw [Matrix.add_apply, hGA_row, hGM_row, Matrix.zero_apply] at e2
    exact e2
  -- `σ'` is analytic, and the equation holds near `v = 0` (the range of `N_ε` is open and
  -- contains `0`), hence for all `v`
  have hσ'a : AnalyticOnNhd ℝ σ' Set.univ := by
    have e : σ' = deriv σ := funext fun z => (hσ z).deriv.symm
    rw [e]
    exact hσa.deriv
  have hopen : IsOpen {v : d → ℝ |
      (Matrix.of fun _ : T => v) ∈ Set.range (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)} :=
    (isOpenMap_rmsNorm hε).isOpen_range.preimage (continuous_pi fun _ => continuous_id)
  have h0 : (0 : d → ℝ) ∈ {v : d → ℝ |
      (Matrix.of fun _ : T => v) ∈ Set.range (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)} :=
    ⟨0, by rw [rmsNorm_zero_tpr]; rfl⟩
  have hall : ∀ (v : d → ℝ) (j : d), (v ᵥ* Ψ) j + ∑ p : (Σ ℓ, hid ℓ),
      (σ (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * η.sumSnd.write p.1 p.2 j
        + σ' (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * (v ⬝ᵥ (η.sumSnd.read p.1)ᵀ p.2)
          * θ.sumSnd.write p.1 p.2 j) = 0 := by
    intro v j
    have hg : AnalyticOnNhd ℝ (fun v : d → ℝ => (v ᵥ* Ψ) j + ∑ p : (Σ ℓ, hid ℓ),
        (σ (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * η.sumSnd.write p.1 p.2 j
          + σ' (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * (v ⬝ᵥ (η.sumSnd.read p.1)ᵀ p.2)
            * θ.sumSnd.write p.1 p.2 j)) Set.univ :=
      (analyticOnNhd_dotProduct_tpr (fun k => Ψ k j)).add
        (Finset.analyticOnNhd_fun_sum _ fun p _ =>
          ((hσa.comp (analyticOnNhd_dotProduct_tpr _) (Set.mapsTo_univ _ _)).mul
            analyticOnNhd_const).add
          (((hσ'a.comp (analyticOnNhd_dotProduct_tpr _) (Set.mapsTo_univ _ _)).mul
            (analyticOnNhd_dotProduct_tpr _)).mul analyticOnNhd_const))
    have hev : (fun v : d → ℝ => (v ᵥ* Ψ) j + ∑ p : (Σ ℓ, hid ℓ),
        (σ (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * η.sumSnd.write p.1 p.2 j
          + σ' (v ⬝ᵥ (θ.sumSnd.read p.1)ᵀ p.2) * (v ⬝ᵥ (η.sumSnd.read p.1)ᵀ p.2)
            * θ.sumSnd.write p.1 p.2 j)) =ᶠ[nhds 0] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds h0) fun w hw => by
        obtain ⟨h, hh⟩ := hw
        exact hrow h w hh j
    exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev (Set.mem_univ v)
  -- Lemma B.3 for the units of all blocks together, with `E`, `D` the identity and the linear
  -- term `x Ψ`: the reads and the writes of the hidden units vanish
  obtain ⟨-, -, hc, -, ha⟩ := hU (fun p => (θ.sumSnd.read p.1)ᵀ p.2) 0
    (fun p => θ.sumSnd.write p.1 p.2) Ψ 0 (fun p => (η.sumSnd.read p.1)ᵀ p.2) 0
    (fun p => η.sumSnd.write p.1 p.2)
    (fun p => hθm.row_ne_zero p.1 p.2) (fun p => hθm.col_ne_zero p.1 p.2) hθm.col_not_collinear
    (by
      intro v
      funext j
      have h := hall v j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      exact h)
  have hmr : ∀ ℓ, η.sumSnd.read ℓ = 0 := fun ℓ => by
    ext k i
    exact congrFun (congrFun hc ⟨ℓ, i⟩) k
  have hmw : ∀ ℓ, η.sumSnd.write ℓ = 0 := fun ℓ => by
    ext i k
    exact congrFun (congrFun ha ⟨ℓ, i⟩) k
  -- so the wide block of the hidden units vanishes along `η`, and `η.sumFst` is flat for `J_0`
  -- of the network of the heads alone
  have hGM0 : ∀ n, GM n = 0 := by
    intro n
    simp only [hGM, hmr, hmw, Matrix.mul_zero, map_zero, Matrix.zero_mul, add_zero,
      Finset.sum_const_zero]
  have hηA : ∀ x, smallWritesLimitNorm (Arch.attentionPos sees (rmsNorm ε) H dh K b)
      (θ.sumFst.ofPos.toPos K b) (η.sumFst.ofPos.toPos K b) x = 0 := by
    intro x
    rw [Params.toPos_ofPos, Params.toPos_ofPos]
    have e := hη x
    rw [smallWritesLimitNorm, hsplit, hGM0, add_zero] at e
    rw [smallWritesLimitNorm]
    simp only [hGA] at e
    exact e
  -- the heads of all blocks (`Residual/DepthAttentionPosRMS.lean`): Steps 1 and 2 of the note
  obtain ⟨Y, Γ, Γ', hYa, hΓR, hEY, hDY, hr, hw⟩ :=
    smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm K b hε t s₁ s₂ h1 h2 htt ht1 ht2 R hR
      hK1 hK2 θ.sumFst.ofPos hθa η.sumFst.ofPos hηA
  rw [Params.ofPos_E, Params.ofPos_E] at hEY
  rw [Params.ofPos_D, Params.ofPos_D] at hDY
  exact ⟨Y, Γ, Γ', hYa, hΓR, hEY, hDY, hr, hw, hmr, hmw⟩


/-! ### Helpers: the space of the flat directions of `J_0` -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper (as `flatEDLin_dtr` of `Residual/DepthTransformerRMS.lean`): the directions
`Y ↦ (E Y, 0, 0, −Y D)` of one change of basis at all hidden states, as a linear map. -/
private def flatEDLin_tpr {A : Arch T d L} (θ : Params A dIn dOut) :
    Matrix d d ℝ →ₗ[ℝ] Params A dIn dOut where
  toFun X := ⟨θ.E * X, 0, 0, -(X * θ.D)⟩
  map_add' X Y := by
    apply Params.ext'
    · exact Matrix.mul_add _ _ _
    · intro ℓ
      exact (add_zero 0).symm
    · intro ℓ
      exact (add_zero 0).symm
    · show -((X + Y) * θ.D) = -(X * θ.D) + -(Y * θ.D)
      rw [Matrix.add_mul, neg_add]
  map_smul' c X := by
    apply Params.ext'
    · exact Matrix.mul_smul _ _ _
    · intro ℓ
      exact (smul_zero c).symm
    · intro ℓ
      exact (smul_zero c).symm
    · show -((c • X) * θ.D) = c • -(X * θ.D)
      rw [Matrix.smul_mul, smul_neg]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirQKLin_dtr`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_tpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirQK θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib, neg_add]
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirVOLin_dtr`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_tpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirVO θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.add_write, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, neg_add]
    · simp [headDirVO]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

/-- Helper (as `commIncl_prm` of `Residual/DepthAttentionPosRMS.lean`): the inclusion of the
families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families of `d_h × d_h`
matrices. -/
private def commIncl_tpr (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_prm`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form
a space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_tpr (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `sumInlLin_dtr`): `η ↦ Params.sumInl η` (a direction of `A` as a direction of the
sum, `0` on the part of `B`) is linear. -/
private def sumInlLin_tpr (A B : Arch T d L) :
    Params A dIn dOut →ₗ[ℝ] Params (A.sum B) dIn dOut where
  toFun η := Params.sumInl η
  map_add' η ζ := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
    · ext a (j | j)
      · rfl
      · exact (add_zero 0).symm
    · ext (i | i) a
      · rfl
      · exact (add_zero 0).symm
  map_smul' c η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
    · ext a (j | j)
      · rfl
      · exact (smul_zero c).symm
    · ext (i | i) a
      · rfl
      · exact (smul_zero c).symm

/-- **Small writes under pre-RMSNorm, attention blocks with a position kernel and MLP blocks,
under the conditions of the proof:** if moreover every matrix that commutes with `R ℓ` commutes with
`K ℓ t' s'` whenever `t'` sees `s'`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem eventually_funDim_smallWrites_attentionPosMlp_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut)
    (hθa : SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericRMS θ.sumSnd) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 (θ.smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2
            + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
              dIn dOut) := by
  classical
  -- the flat directions of `J_0` lie in the range of the linear map `Φ`:
  -- `(Y, Γ, Γ') ↦ (E Y, 0, 0, −Y D) + (headDirQK θ_A Γ + headDirVO θ_A Γ', 0)` on antisymmetric
  -- `Y`, `Γ ℓ i` in the commutant of `R ℓ` and any `Γ' ℓ i`, with `0` at the hidden units (the
  -- first theorem; `θ_A = θ.sumFst.ofPos`, carried to `Arch.attentionPos` by `toPos`)
  let Φ := ((flatEDLin_tpr θ).comp (antisymmetric d).subtype).coprod
    ((sumInlLin_tpr (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
      (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid)).comp
      ((Params.posEquiv K b).toLinearMap ∘ₗ
        (((headDirQKLin_tpr θ.sumFst.ofPos).coprod (headDirVOLin_tpr θ.sumFst.ofPos)) ∘ₗ
          (commIncl_tpr R).prodMap LinearMap.id)))
  have hV : ∀ η, (∀ x, smallWritesLimitNorm
      (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) θ η x = 0)
      → η ∈ LinearMap.range Φ := by
    intro η hη
    obtain ⟨Y, Γ, Γ', hYa, hΓR, hE, hD, hr, hw, hmr, hmw⟩ :=
      smallWritesLimitNorm_eq_zero_attentionPosMlp_rmsNorm K b hε hσ hσa hU t s₁ s₂ h1 h2 htt
        ht1 ht2 R hR hK1 hK2 θ hθa hθm η hη
    refine ⟨(⟨Y, hYa⟩, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), ?_⟩
    apply Params.ext'
    · show θ.E * Y + ((0 : Matrix dIn d ℝ) + 0) = η.E
      rw [add_zero, add_zero, hE]
    · intro ℓ
      ext a (j | j)
      -- the columns of the heads: those of `headDirQK θ_A Γ + headDirVO θ_A Γ'`
      · show (0 : ℝ) + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K
            b).read ℓ a j = η.read ℓ a (Sum.inl j)
        rw [zero_add, Params.toPos_read, ← hr ℓ, Params.ofPos_read]
        rfl
      -- the columns of the hidden units: `0`
      · show (0 : ℝ) + 0 = η.read ℓ a (Sum.inr j)
        rw [zero_add]
        exact (congrFun (congrFun (hmr ℓ) a) j).symm
    · intro ℓ
      ext (i | i) c
      · show (0 : ℝ) + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K
            b).write ℓ i c = η.write ℓ (Sum.inl i) c
        rw [zero_add, Params.toPos_write, ← hw ℓ, Params.ofPos_write]
        rfl
      · show (0 : ℝ) + 0 = η.write ℓ (Sum.inr i) c
        rw [zero_add]
        exact (congrFun (congrFun (hmw ℓ) i) c).symm
    · show -(Y * θ.D) + ((0 : Matrix d dOut ℝ) + 0) = η.D
      rw [add_zero, add_zero, hD]
  -- `dim V ≤ d(d−1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, the dimension of the domain of the map
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    have h := LinearMap.finrank_range_le Φ
    rwa [Module.finrank_prod, finrank_antisymmetric, finrank_heads_tpr] at h
  -- the rank conditions of the upper bound, from those of `θ_A`
  have hE : θ.E.rank = Fintype.card d := by
    have h := hθa.rank_E
    rw [Params.ofPos_E] at h
    exact h
  -- `≥`: "The rank" of the proof of Lemma A.27 (`N_ε` and the blocks are analytic); `≤`: the
  -- upper bound for residual networks of attention blocks with a position kernel and MLP
  -- blocks under pre-RMSNorm, as `θ ↦ θ_τ` changes neither `E` nor the reads
  filter_upwards [eventually_funDim_smallWrites_ge_norm
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) θ
    (analyticOnNhd_rmsNorm hε)
    (fun ℓ => analyticOnNhd_f_sum
      (analyticOnNhd_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ)
      (analyticOnNhd_f_mlp hσa ℓ)) _ hV] with τ hτ
  have hle := funDim_add_le_residual_attentionPosMlp_rmsNorm K b R ε hcomm (θ.smallWrites τ)
    hE hθa.rank_Q hθa.rank_V
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hle hdim ⊢
  omega


/-! ### Helpers: generic parameters of the MLP part -/

/-- Helper (as `rank_eq_of_isUnit_det_rows_dtr` of `Residual/DepthTransformerRMS.lean`): a
matrix with `d` columns has rank `d` if some `d` of its rows form an invertible matrix. -/
private theorem rank_eq_of_isUnit_det_rows_tpr {m : Type*} (M : Matrix m d ℝ) (ρ : d ↪ m)
    (h : IsUnit (M.submatrix ρ id).det) : M.rank = Fintype.card d :=
  le_antisymm (Matrix.rank_le_card_width M)
    ((Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)).symm.le.trans
      (Matrix.rank_submatrix_le M ρ id))

/-- Helper (a copy of `ae_smallWritesGenericRMS_dtr` of `Residual/DepthTransformerRMS.lean`, as
`ae_smallWritesGenericRMS` of `Residual/DepthMlpRMS.lean` without its `[Nonempty T]`): the
conditions of Lemma A.27 under pre-RMSNorm, for MLP blocks, hold at generic parameters. -/
private theorem ae_smallWritesGenericRMS_tpr
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, SmallWritesGenericRMS θ := by
  classical
  -- two distinct coordinates of `h`, `d` rows of `E`, `d` columns of `D`
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card d by omega)
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨cD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  -- the parameters with all entries `1`
  let θ₁ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut :=
    ⟨Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1,
      Matrix.of fun _ _ => 1⟩
  -- the entries of the reads and of the writes are linear, hence analytic, in the parameters
  have hR : ∀ (ℓ : Fin L) (k : d) (i : hid ℓ), AnalyticOnNhd ℝ
      (fun θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut => θ.read ℓ k i)
      Set.univ := fun ℓ k i =>
    analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ k i).comp
      (Params.linRead (A := Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn)
        (dOut := dOut) ℓ))
  have hW : ∀ (ℓ : Fin L) (i : hid ℓ) (k : d), AnalyticOnNhd ℝ
      (fun θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut => θ.write ℓ i k)
      Set.univ := fun ℓ i k =>
    analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ i k).comp
      (Params.linWrite (A := Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn)
        (dOut := dOut) ℓ))
  -- the ranks of `E` and `D`: invertible minors
  have h1 := ae_isUnit_det_submatrix μ
  -- the rows of the writes are nonzero: their entries at `k₁` are
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), θ.write ℓ i k₁ ≠ 0 :=
    ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i =>
      ae_ne_zero_of_analytic μ (hW ℓ i k₁) ⟨θ₁, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  -- the columns of the reads are nonzero: their entries at `k₁` are
  have h3 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), θ.read ℓ k₁ i ≠ 0 :=
    ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i =>
      ae_ne_zero_of_analytic μ (hR ℓ k₁ i) ⟨θ₁, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  -- two columns of distinct units, of one block or of two blocks, are not collinear: a `2 × 2`
  -- minor does not vanish
  have h4 : ∀ᵐ θ ∂μ, ∀ p q : (Σ ℓ, hid ℓ), p ≠ q →
      θ.read p.1 k₁ p.2 * θ.read q.1 k₂ q.2 - θ.read q.1 k₁ q.2 * θ.read p.1 k₂ p.2 ≠ 0 := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h => absurd hpq h
    · -- witness: the reads of all blocks side by side are `E₀ W₀`, with a nonzero minor
      obtain ⟨E₀, W₀, hEW⟩ := exists_minor_ne_zero hk hk hpq
      let θ₀ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut :=
        ⟨0, fun ℓ => Matrix.of fun k i => (E₀ * W₀) k ⟨ℓ, i⟩, 0, 0⟩
      have hg : AnalyticOnNhd ℝ
          (fun θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut =>
            θ.read p.1 k₁ p.2 * θ.read q.1 k₂ q.2 - θ.read q.1 k₁ q.2 * θ.read p.1 k₂ p.2)
          Set.univ :=
        ((hR p.1 k₁ p.2).mul (hR q.1 k₂ q.2)).sub ((hR q.1 k₁ q.2).mul (hR p.1 k₂ p.2))
      exact (ae_ne_zero_of_analytic μ hg ⟨θ₀, hEW⟩).mono fun _ h _ => h
  filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4
  refine ⟨rank_eq_of_isUnit_det_rows_tpr θ.E ρ (h1.2.2.1 ρ),
    rank_eq_card_of_isUnit_det θ.D cD (h1.2.1 cD), fun ℓ i hi => h2 ℓ i (congrFun hi k₁),
    fun ℓ i hi => h3 ℓ i (congrFun hi k₁), ?_⟩
  -- if `c_p = r c_q`, the minor of the columns `p`, `q` vanishes
  intro p q hpq r hr
  have e1 : θ.read p.1 k₁ p.2 = r * θ.read q.1 k₁ q.2 := congrFun hr k₁
  have e2 : θ.read p.1 k₂ p.2 = r * θ.read q.1 k₂ q.2 := congrFun hr k₂
  apply h4 p q hpq
  rw [e1, e2]
  ring

/-- **The conditions of the proof hold at generic parameters,** for `d_in, d_out ≥ d ≥ 2`,
heads of width `1 ≤ d_h ≤ d`, invertible matrices `R ℓ` and blocks of any widths. -/
theorem ae_smallWritesGeneric_attentionPosMlp_rmsNorm
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R
      ∧ SmallWritesGenericRMS θ.sumSnd := by
  -- the conditions on the heads at generic parameters of `Arch.attentionPos`: the continuous
  -- linear equivalence `ofPos` maps an additive Haar measure to one of `Arch.attention`
  let e : Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  have hA : ∀ᵐ θ ∂(Measure.addHaar : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut)),
      SmallWritesGenericAttentionPosRMS θ.ofPos R := by
    filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable
      (ae_smallWritesGenericAttentionPosRMS (Measure.addHaar.map e) hd hdIn hdOut hdh hdh0 R
        hR)] with θ hθ
    exact hθ
  -- the conditions on the heads hold for the first part, those on the hidden units for the
  -- second part, of generic parameters of the sum (`Generic/Sum.lean`)
  filter_upwards [ae_sumFst μ hA,
    ae_sumSnd μ (ae_smallWritesGenericRMS_tpr Measure.addHaar hd hdIn hdOut)] with θ hA1 hA2
  exact ⟨hA1, hA2⟩

/-- **Theorem 2 of the note, attention blocks with a position kernel and MLP blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the
functional dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  -- one parameter `θ₀` with the conditions of the proof, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P − d(d−1)/2 − s`
  obtain ⟨θ₀, hθa, hθm⟩ :=
    (ae_smallWritesGeneric_attentionPosMlp_rmsNorm K b μ hd hdIn hdOut hdh hdh0 R hR).exists
  obtain ⟨τ, hτ⟩ := (eventually_funDim_smallWrites_attentionPosMlp_rmsNorm K b hε hσ hσa hU t s₁
    s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm θ₀ hθa hθm).exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic outputs) and `fd(θ) ≤ P − d(d−1)/2 − s`
  filter_upwards [ae_funDim_ge (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1
      (fun ℓ => analyticOnNhd_f_sum
        (analyticOnNhd_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ)
        (analyticOnNhd_f_mlp hσa ℓ)) (analyticOnNhd_rmsNorm hε) μ (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPosMlp_rmsNorm K b R ε hcomm μ hdIn hdh] with θ hA1 hA2
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hτ hA2 ⊢
  omega

/-- **Theorem 2 of the note, the gain, under pre-RMSNorm with `ε > 0`:** if moreover every block
has total width `H d_h + d_hidden ≥ d`, at almost every parameter the skips raise the functional
dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm_ge_add [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ := by
  -- `fd₁ = P − d(d−1)/2 − s` and `fd₀ ≤ P − (L + 1) d(d−1)/2 − s`
  filter_upwards [ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hσ hσa hU μ hd hdIn hdOut
      hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm K b R ε hcomm μ hdIn hdh hW]
    with θ hA1 hA2
  rw [add_one_mul] at hA2
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hA1 hA2 ⊢
  omega

/-- **Theorem 2 of the note for attention blocks with a position kernel and tanh blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the functional
dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_tanh_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees Real.tanh (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_tanh analyticOnNhd_tanh
    (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

/-- **Theorem 2 of the note for attention blocks with a position kernel and GELU blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the functional
dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_gelu_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
    (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

end Skips

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with the standard angles, and GELU blocks -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note for a transformer with rotary embeddings and GELU blocks,
under pre-RMSNorm with `ε > 0`:** `L` blocks in any order, the attention blocks with heads of width
`d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the angles `10000^{−2j/d_h}`, the MLP blocks with
GELU, on the tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and
itself. At almost every parameter `fd + (d(d−1)/2 + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²)) = P`. -/
theorem ae_funDim_attentionRotaryStandard_gelu_residual_rmsNorm (hε : 0 < ε) (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu (rmsNorm ε) H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu
          (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrices are orthogonal, hence invertible; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ => by
    rw [hcard ℓ]; exact hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1 ≠ 2`, `0 ≠ 2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp1
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp2
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  -- the commutant of the rotary matrix with the standard angles has dimension `2 m ℓ`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (rotaryPow (standardAngle (m ℓ)) 1)) = 2 * m ℓ :=
    fun ℓ => by
      rw [finrank_commutant_rotaryPow (standardAngle (m ℓ)) (sin_standardAngle_ne_zero (m ℓ))
        (cos_standardAngle_ne (m ℓ)), Fintype.card_fin]
  have h := ae_funDim_attentionPos_gelu_residual_rmsNorm (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hε μ hd hdIn hdOut hdh'
    hdh0 2 1 0 h1 h2 h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **The gain for a transformer with rotary embeddings and GELU blocks, under pre-RMSNorm with `ε
> 0`:** if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter
the skips raise the functional dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionRotaryStandard_gelu_residual_rmsNorm_ge_add (hε : 0 < ε) (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu (rmsNorm ε) H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosMlp sees gelu (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ := by
  -- the rotary matrices are orthogonal, hence invertible; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ => by
    rw [hcard ℓ]; exact hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  have hW' : ∀ ℓ, Fintype.card d
      ≤ Fintype.card (H ℓ) * Fintype.card (Fin (m ℓ) × Fin 2) + Fintype.card (hid ℓ) :=
    fun ℓ => by rw [hcard ℓ]; exact hW ℓ
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1 ≠ 2`, `0 ≠ 2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp1
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp2
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_ge_add (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hε hasDerivAt_gelu
    analyticOnNhd_gelu (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hdh' hdh0 hW' 2 1 0 h1 h2 h22 h21
    h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm

end Skips