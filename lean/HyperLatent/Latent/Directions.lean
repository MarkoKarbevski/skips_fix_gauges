import HyperLatent.Latent.FreeForm
import SkipsLean.Network.AttentionAnalytic

/-!
# The directions of the symmetries of latent attention

Paper, Proposition 1 and the step "Upper bound" of the proof of Theorem 2: the change of basis (2)
and the maps (i) to (v) "preserve the function, so their directions are flat. For almost all weights
they are independent."

* `fderiv_mlaVal_mlaDir`, `fderiv_mlaScore_mlaDir`: along the directions of the maps (i) to (v)
  (`mlaDir` in `HyperLatent/Latent/HeadForm.lean`) no value moves, and no score at the pairs of
  tokens that the mask allows.
* `hasDerivAt_mlaLayer`: the derivative of the layer along a curve on which these scores do not
  move.
* `mlaDir_injective`: the directions are independent if `W_DKV`, `W_DQ`, `W_KR`, `W_UQ,i` and
  `W_UV,i` have independent columns.
* `mlaBasisDir`: the direction of the change of basis (2) at the layer.
* `hasSymmetries_mla`: a layer of latent attention has the symmetries counted by Proposition 1, and
  the change of basis (2).
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

/-! ### The directions move no value and no score -/

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **Along the directions of the maps (i) to (v) no value moves.** -/
theorem fderiv_mlaVal_mlaDir {ν ν' : Normalization} (hν : ν.Pos) (Rot : Matrix dR dR ℝ) (i : H)
    (q : MlaWt d H dh dc dq dR) (x : MlaLie H dh dc dq dR ν ν' Rot) (b : d → ℝ) :
    fderiv ℝ (fun q' => mlaVal ν i q' b) q (mlaDir ν ν' Rot q x) = 0 := by
  obtain ⟨⟨γ, hγ⟩, γ', ζ, κ, κ'⟩ := x
  rw [fderiv_mlaVal hν]
  show fderiv ℝ ν.row (b ᵥ* q.1.DKV) (b ᵥ* (q.1.DKV * γ)) ᵥ* (q.1.UV i * headWrite q.2 i)
    + ν.row (b ᵥ* q.1.DKV) ᵥ* ((q.1.UV i * κ' i - γ * q.1.UV i) * headWrite q.2 i
      + q.1.UV i * -(κ' i * headWrite q.2 i)) = 0
  -- the latent moves along `ν(b W_DKV) γ`, and `V_i` along `-γ V_i`
  have e0 : fderiv ℝ ν.row (b ᵥ* q.1.DKV) (b ᵥ* (q.1.DKV * γ)) = ν.row (b ᵥ* q.1.DKV) ᵥ* γ := by
    rw [← vecMul_vecMul, Normalization.fderiv_row_vecMul hν hγ]
  rw [e0, vecMul_vecMul, ← vecMul_add]
  have e : γ * (q.1.UV i * headWrite q.2 i) + ((q.1.UV i * κ' i - γ * q.1.UV i) * headWrite q.2 i
      + q.1.UV i * -(κ' i * headWrite q.2 i)) = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [e, vecMul_zero]

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] in
/-- **Along the directions of the maps (i) to (v) no score moves,** if every matrix that commutes
with `𝓡` commutes with the kernel of the pair of tokens. -/
theorem fderiv_mlaScore_mlaDir {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos)
    {Rot Kr : Matrix dR dR ℝ}
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : ∀ Γ : Matrix dR dR ℝ, Γ * Rot = Rot * Γ → Γ * Kr = Kr * Γ) (i : H)
    (q : MlaWt d H dh dc dq dR) (x : MlaLie H dh dc dq dR ν ν' Rot) (a b : d → ℝ) :
    fderiv ℝ (fun q' => mlaScore ν ν' Kr i q' a b) q (mlaDir ν ν' Rot q x) = 0 := by
  obtain ⟨⟨γ, hγ⟩, ⟨γ', hγ'⟩, ⟨ζ, hζ⟩, κ, κ'⟩ := x
  -- `ζ^⊤` commutes with `𝓡` as `ζ` does, hence with the kernel
  have r1 : Rot * Rotᵀ = 1 := (mem_orthogonalGroup_iff dR ℝ).1 hR
  have r2 : Rotᵀ * Rot = 1 := (mem_orthogonalGroup_iff' dR ℝ).1 hR
  have h1 : ζᵀ * Rot = Rot * ζᵀ := by
    have e : Rotᵀ * ζᵀ = ζᵀ * Rotᵀ := by
      have e1 := congrArg Matrix.transpose (show ζ * Rot = Rot * ζ from hζ)
      rwa [Matrix.transpose_mul, Matrix.transpose_mul] at e1
    calc ζᵀ * Rot = Rot * (Rotᵀ * ζᵀ) * Rot := by rw [← Matrix.mul_assoc, r1, Matrix.one_mul]
      _ = Rot * ζᵀ := by rw [e, Matrix.mul_assoc, Matrix.mul_assoc, r2, Matrix.mul_one]
  have h2 : ζᵀ * Kr = Kr * ζᵀ := hK _ h1
  -- the columns `k_i(b, δ)` move along `-γ' k_i(b, δ)`
  have h3 : mlaColDir ν Kr i q.1 (mlaDir ν ν' Rot q (⟨γ, hγ⟩, ⟨γ', hγ'⟩, ⟨ζ, hζ⟩, κ, κ')).1 b
      = -(γ' *ᵥ mlaCol ν Kr i q.1 b) := by
    show ((q.1.UQ i * κ i - γ' * q.1.UQ i) * (q.1.UK i)ᵀ
        + q.1.UQ i * (-(q.1.UK i * (κ i)ᵀ) - γ * q.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* q.1.DKV)
      + (q.1.UQ i * (q.1.UK i)ᵀ) *ᵥ fderiv ℝ ν.row (b ᵥ* q.1.DKV) (b ᵥ* (q.1.DKV * γ))
      + ((-(q.1.QR i * ζᵀ) - γ' * q.1.QR i) * Kr * q.1.KRᵀ
        + q.1.QR i * Kr * (q.1.KR * ζ)ᵀ) *ᵥ b = _
    rw [← vecMul_vecMul, Normalization.fderiv_row_vecMul hν hγ, ← mulVec_transpose γ,
      mulVec_mulVec, ← add_mulVec, mlaCol, mulVec_add, mulVec_mulVec, mulVec_mulVec, neg_add,
      ← neg_mulVec, ← neg_mulVec]
    have e1 : (q.1.UQ i * κ i - γ' * q.1.UQ i) * (q.1.UK i)ᵀ
        + q.1.UQ i * (-(q.1.UK i * (κ i)ᵀ) - γ * q.1.UK i)ᵀ + q.1.UQ i * (q.1.UK i)ᵀ * γᵀ
        = -(γ' * (q.1.UQ i * (q.1.UK i)ᵀ)) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
        Matrix.mul_assoc]
      abel
    have e2 : (-(q.1.QR i * ζᵀ) - γ' * q.1.QR i) * Kr * q.1.KRᵀ
        + q.1.QR i * Kr * (q.1.KR * ζ)ᵀ = -(γ' * (q.1.QR i * Kr * q.1.KRᵀ)) := by
      have e3 : q.1.QR i * (ζᵀ * (Kr * q.1.KRᵀ)) = q.1.QR i * (Kr * (ζᵀ * q.1.KRᵀ)) := by
        rw [← Matrix.mul_assoc ζᵀ, h2, Matrix.mul_assoc]
      simp only [Matrix.transpose_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, e3]
      abel
    rw [e1, e2]
  rw [fderiv_mlaScore hν hν', h3]
  -- and `ν'(a W_DQ)` moves along `ν'(a W_DQ) γ'`
  have h4 : fderiv ℝ ν'.row (a ᵥ* q.1.DQ)
      (a ᵥ* (mlaDir ν ν' Rot q (⟨γ, hγ⟩, ⟨γ', hγ'⟩, ⟨ζ, hζ⟩, κ, κ')).1.DQ)
      = ν'.row (a ᵥ* q.1.DQ) ᵥ* γ' := by
    show fderiv ℝ ν'.row (a ᵥ* q.1.DQ) (a ᵥ* (q.1.DQ * γ')) = _
    rw [← vecMul_vecMul, Normalization.fderiv_row_vecMul hν' hγ']
  rw [h4, dotProduct_neg, dotProduct_mulVec, add_neg_cancel, mul_zero]

omit [DecidableEq d] [Fintype H] in
/-- **The directions are independent** if `W_DKV`, `W_DQ`, `W_KR`, `W_UQ,i` and `W_UV,i` have
independent columns. -/
theorem mlaDir_injective (ν ν' : Normalization)
    (Rot : Matrix dR dR ℝ) {q : MlaWt d H dh dc dq dR}
    (h1 : q.1.DKV.rank = Fintype.card dc) (h2 : q.1.DQ.rank = Fintype.card dq)
    (h3 : q.1.KR.rank = Fintype.card dR) (h4 : ∀ i, (q.1.UQ i).rank = Fintype.card dh)
    (h5 : ∀ i, (q.1.UV i).rank = Fintype.card dh) : Function.Injective (mlaDir ν ν' Rot q) := by
  -- a matrix with independent columns can be cancelled
  have hc : ∀ {m n p : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
      {A : Matrix m n ℝ} {X : Matrix n p ℝ}, A.rank = Fintype.card n → A * X = 0 → X = 0 := by
    intro m n p _ _ _ _ A X hA hX
    obtain ⟨L, hL⟩ := exists_left_inverse_mlh hA
    exact mul_left_cancel_mlh hL (hX.trans (Matrix.mul_zero A).symm)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨γ, hγ⟩, ⟨γ', hγ'⟩, ⟨ζ, hζ⟩, κ, κ'⟩ := x
  -- first `γ = 0`, `γ' = 0` and `ζ = 0`
  have e1 : γ = 0 := hc h1 (congrArg (fun r => r.1.DKV) hx)
  have e2 : γ' = 0 := hc h2 (congrArg (fun r => r.1.DQ) hx)
  have e3 : ζ = 0 := hc h3 (congrArg (fun r => r.1.KR) hx)
  -- then `κ_i = 0` and `κ'_i = 0`
  have e4 : κ = 0 := funext fun i => hc (h4 i) (by
    have e : q.1.UQ i * κ i - γ' * q.1.UQ i = 0 := congrArg (fun r => r.1.UQ i) hx
    rwa [e2, Matrix.zero_mul, sub_zero] at e)
  have e5 : κ' = 0 := funext fun i => hc (h5 i) (by
    have e : q.1.UV i * κ' i - γ * q.1.UV i = 0 := congrArg (fun r => r.1.UV i) hx
    rwa [e1, Matrix.zero_mul, sub_zero] at e)
  subst e1 e2 e3 e4 e5
  rfl

/-! ### The layer along a curve -/

section Lines

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative along a line is the derivative along its direction. -/
theorem hasDerivAt_comp_line_mld {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (x' : E) :
    HasDerivAt (fun τ : ℝ => f (x + τ • x')) (fderiv ℝ f x x') 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_mlh x x')
    (by rw [zero_smul, add_zero])

/-- An analytic map of two variables is differentiable in the first one. -/
theorem differentiableAt_left_mld {J : E × F → G} (hJ : AnalyticOnNhd ℝ J Set.univ) (x : E)
    (y : F) : DifferentiableAt ℝ (fun z => J (z, y)) x :=
  (hJ (x, y) (Set.mem_univ _)).differentiableAt.comp (f := fun z => (z, y)) x
    (hasFDerivAt_prodMk_left x y).differentiableAt

/-- **The two partial derivatives** of a map of two variables add up to its derivative. -/
theorem fderiv_add_fderiv_mld {J : E × F → G} {x : E} {y : F} (hJ : DifferentiableAt ℝ J (x, y))
    (x' : E) (y' : F) : fderiv ℝ (fun z => J (z, y)) x x' + fderiv ℝ (fun z => J (x, z)) y y'
      = fderiv ℝ J (x, y) (x', y') := by
  have h1 := (HasFDerivAt.comp (g := J) (f := fun z => (z, y)) x hJ.hasFDerivAt
    (hasFDerivAt_prodMk_left x y)).fderiv
  have h2 := (HasFDerivAt.comp (g := J) (f := fun z => (x, z)) y hJ.hasFDerivAt
    (hasFDerivAt_prodMk_right x y)).fderiv
  have e1 : fderiv ℝ (fun z => J (z, y)) x x' = fderiv ℝ J (x, y) (x', 0) :=
    DFunLike.congr_fun h1 x'
  have e2 : fderiv ℝ (fun z => J (x, z)) y y' = fderiv ℝ J (x, y) (0, y') :=
    DFunLike.congr_fun h2 y'
  rw [e1, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end Lines

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- **The layer is analytic** in its weights and its input together. -/
theorem analyticOnNhd_mlaLayer (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) :
    AnalyticOnNhd ℝ (fun p : MlaWt d H dh dc dq dR × Matrix T d ℝ =>
      mlaLayer sees K ν ν' p.1.1 p.1.2 p.2) Set.univ := by
  refine AnalyticOnNhd.pi fun t => ?_
  simp only [mlaLayer_apply]
  -- the rows of the input
  have hv : ∀ r, AnalyticOnNhd ℝ (fun p : MlaWt d H dh dc dq dR × Matrix T d ℝ => p.2 r)
      Set.univ := fun r => analyticOnNhd_pi_iff.1 analyticOnNhd_snd r
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun t' _ => ?_
  refine AnalyticOnNhd.smul ?_ (analyticOnNhd_mlaVal hν i analyticOnNhd_fst (hv t'))
  -- the weights are analytic in the scores
  have hZ : AnalyticOnNhd ℝ (fun p : MlaWt d H dh dc dq dR × Matrix T d ℝ =>
      (Matrix.of fun r r' => mlaScore ν ν' (K r r') i p.1 (p.2 r) (p.2 r') : Matrix T T ℝ))
      Set.univ := AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun r' =>
    analyticOnNhd_mlaScore hν hν' (K r r') i analyticOnNhd_fst (hv r) (hv r')
  have hA := (Skips.analyticOnNhd_attnWeights sees).comp hZ (Set.mapsTo_univ _ _)
  exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hA t) t'

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- **The derivative of the layer along a curve** of weights and inputs on which the scores do not
move at the pairs of tokens that the mask allows: only the values move. -/
theorem hasDerivAt_mlaLayer (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) {q : ℝ → MlaWt d H dh dc dq dR}
    {v : ℝ → Matrix T d ℝ} {y : H → T → d → ℝ}
    (hs : ∀ i r r', sees r r' →
      HasDerivAt (fun τ => mlaScore ν ν' (K r r') i (q τ) (v τ r) (v τ r')) 0 0)
    (hy : ∀ i t', HasDerivAt (fun τ => mlaVal ν i (q τ) (v τ t')) (y i t') 0) :
    HasDerivAt (fun τ => mlaLayer sees K ν ν' (q τ).1 (q τ).2 (v τ))
      (fun t => ∑ i, ∑ t', Skips.attnWeights sees (Matrix.of fun r r' =>
        mlaScore ν ν' (K r r') i (q 0) (v 0 r) (v 0 r')) t t' • y i t') 0 := by
  refine hasDerivAt_pi.2 fun t => ?_
  simp only [mlaLayer_apply]
  -- the scores at the pairs that the mask does not allow can be replaced by zero
  let Z : H → ℝ → Matrix T T ℝ := fun i τ => Matrix.of fun r r' =>
    if sees r r' then mlaScore ν ν' (K r r') i (q τ) (v τ r) (v τ r') else 0
  have hZ : ∀ i τ, Skips.attnWeights sees (Matrix.of fun r r' =>
      mlaScore ν ν' (K r r') i (q τ) (v τ r) (v τ r')) = Skips.attnWeights sees (Z i τ) := by
    intro i τ
    have hE : ∀ r r', (if sees r r' then Real.exp (Z i τ r r') else 0)
        = if sees r r' then Real.exp (mlaScore ν ν' (K r r') i (q τ) (v τ r) (v τ r')) else 0 := by
      intro r r'
      by_cases h : sees r r'
      · simp only [Z, Matrix.of_apply, h, ite_true]
      · simp only [h, ite_false]
    ext r r'
    simp only [Skips.attnWeights, Matrix.of_apply, hE]
    by_cases h : sees r r'
    · simp only [Z, Matrix.of_apply, h, ite_true]
    · simp only [h, ite_false]
  have hZ' : ∀ i, HasDerivAt (Z i) 0 0 := fun i => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2
    fun r' => by
      by_cases h : sees r r'
      · simp only [Z, Matrix.of_apply, h, ite_true]
        exact hs i r r' h
      · simp only [Z, Matrix.of_apply, h, ite_false]
        exact hasDerivAt_const _ _
  -- so the attention weights do not move
  have hA : ∀ i t', HasDerivAt (fun τ => Skips.attnWeights sees (Z i τ) t t') 0 0 := by
    intro i t'
    have h1 := ((Skips.analyticOnNhd_attnWeights sees (Z i 0)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hZ' i)
    rw [map_zero] at h1
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) t'
  simp only [hZ]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun t' _ =>
    (hA i t').fun_smul (hy i t')).congr_deriv ?_
  simp only [zero_smul, add_zero]

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] in
/-- **The directions of the maps (i) to (v) are flat:** the layer does not move along them. -/
theorem fderiv_mlaLayer_mlaDir (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {Rot : Matrix dR dR ℝ} {ν ν' : Normalization} (hν : ν.Pos)
    (hν' : ν'.Pos)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hK : CommutesWith sees K Rot)
    (q : MlaWt d H dh dc dq dR) (x : MlaLie H dh dc dq dR ν ν' Rot) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : MlaWt d H dh dc dq dR => mlaLayer sees K ν ν' q'.1 q'.2 v) q
      (mlaDir ν ν' Rot q x) = 0 := by
  have hq := differentiableAt_left_mld (J := fun p : MlaWt d H dh dc dq dR × Matrix T d ℝ =>
    mlaLayer sees K ν ν' p.1.1 p.1.2 p.2) (analyticOnNhd_mlaLayer sees K hν hν') q v
  refine fderiv_eq_of_line_mlh hq ?_
  -- neither the scores that the mask allows nor the values move
  have hs : ∀ i r r', sees r r' → HasDerivAt (fun τ : ℝ =>
      mlaScore ν ν' (K r r') i (q + τ • mlaDir ν ν' Rot q x) (v r) (v r')) 0 0 := by
    intro i r r' hrr
    have e := hasDerivAt_comp_line_mld (f := fun q' => mlaScore ν ν' (K r r') i q' (v r) (v r'))
      (analyticOnNhd_mlaScore hν hν' (K r r') i analyticOnNhd_id analyticOnNhd_const
        analyticOnNhd_const q (Set.mem_univ _)).differentiableAt (mlaDir ν ν' Rot q x)
    exact e.congr_deriv (fderiv_mlaScore_mlaDir hν hν' hR (fun Γ hΓ => hK Γ hΓ r r' hrr) i q x _ _)
  have hy : ∀ i t', HasDerivAt (fun τ : ℝ =>
      mlaVal ν i (q + τ • mlaDir ν ν' Rot q x) (v t')) 0 0 := by
    intro i t'
    have e := hasDerivAt_comp_line_mld (f := fun q' => mlaVal ν i q' (v t'))
      (analyticOnNhd_mlaVal hν i analyticOnNhd_id analyticOnNhd_const q
        (Set.mem_univ _)).differentiableAt (mlaDir ν ν' Rot q x)
    exact e.congr_deriv (fderiv_mlaVal_mlaDir hν Rot i q x _)
  have h := hasDerivAt_mlaLayer sees K ν ν' (q := fun τ => q + τ • mlaDir ν ν' Rot q x)
    (v := fun _ => v)
    (y := fun _ _ => 0) hs hy
  refine h.congr_deriv (funext fun t => ?_)
  simp only [smul_zero, Finset.sum_const_zero]
  rfl

/-! ### The change of basis -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dq] [DecidableEq dR] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq]
  [Fintype dR] in
/-- **The direction of the change of basis (2)** at the weights `q`: the reads `W_DKV`, `W_DQ` and
`W_KR` move along `-Y W_read`, and the write along `W_write Y`. -/
def mlaBasisDir (q : MlaWt d H dh dc dq dR) : Matrix d d ℝ →ₗ[ℝ] MlaWt d H dh dc dq dR where
  toFun Y := ((-(Y * q.1.DKV), -(Y * q.1.DQ), -(Y * q.1.KR), 0, 0, 0, 0), q.2 * Y)
  map_add' Y Y' := by
    simp only [Matrix.add_mul, Matrix.mul_add, neg_add, Prod.mk_add_mk, add_zero]
  map_smul' c Y := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, Prod.smul_mk, smul_zero,
      RingHom.id_apply]

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- **The change of basis (2) of a layer of latent attention, to first order:** if the input moves
along `v Y` and the weights along `mlaBasisDir q Y`, the output moves along `𝓛(v) Y`. -/
theorem fderiv_mlaLayer_basis (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos)
    (q : MlaWt d H dh dc dq dR) (Y : Matrix d d ℝ) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : MlaWt d H dh dc dq dR => mlaLayer sees K ν ν' q'.1 q'.2 v) q
        (mlaBasisDir q Y)
      + fderiv ℝ (fun v' => mlaLayer sees K ν ν' q.1 q.2 v') v (v * Y)
      = mlaLayer sees K ν ν' q.1 q.2 v * Y := by
  -- the two derivatives add up to the derivative along one line
  have hJ := (analyticOnNhd_mlaLayer (d := d) (H := H) (dh := dh) (dc := dc) (dq := dq) sees K hν
    hν'
    (q, v) (Set.mem_univ _)).differentiableAt
  refine (fderiv_add_fderiv_mld hJ (mlaBasisDir q Y) (v * Y)).trans ?_
  refine fderiv_eq_of_line_mlh hJ ?_
  -- along this line the rows of `v W_DKV`, `v W_DQ` and `v W_KR` do not move
  have hl : ∀ {n : Type} [Fintype n] (M : Matrix d n ℝ) (r : T),
      HasDerivAt (fun τ : ℝ => (v r + τ • (v * Y) r) ᵥ* (M + τ • -(Y * M))) 0 0 := by
    intro n _ M r
    refine (hasDerivAt_vecMul_mlh (hasDerivAt_line_mlh (v r) ((v * Y) r))
      (hasDerivAt_line_mlh M (-(Y * M)))).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [Matrix.mul_apply_eq_vecMul, vecMul_vecMul, vecMul_neg, add_neg_cancel]
  have hl' : ∀ {ν₀ : Normalization} (_ : ν₀.Pos) {n : Type} [Fintype n] (M : Matrix d n ℝ) (r : T),
      HasDerivAt (fun τ : ℝ => ν₀.row ((v r + τ • (v * Y) r) ᵥ* (M + τ • -(Y * M)))) 0 0 := by
    intro ν₀ hν₀ n _ M r
    have e := (Normalization.differentiable_row hν₀ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl M r)
    rwa [map_zero] at e
  -- the matrices inside the layer stay the same
  have hc : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (M : X) (τ : ℝ), M + τ • (0 : X) = M :=
    fun M τ => by rw [smul_zero, add_zero]
  have h := hasDerivAt_mlaLayer sees K ν ν' (q := fun τ => q + τ • mlaBasisDir q Y)
    (v := fun τ => v + τ • (v * Y)) (y := fun i t' => mlaVal ν i q (v t') ᵥ* Y)
    (fun i r r' _ => ?_) fun i t' => ?_
  · refine h.congr_deriv (funext fun t => ?_)
    rw [Matrix.mul_apply_eq_vecMul, mlaLayer_apply, Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_vecMul]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [zero_smul, add_zero]
    exact (smul_vecMul _ _ _).symm
  · -- the scores: `k_i(b, δ)` depends on `b W_DKV` and `b W_KR` only
    have e1 := hasDerivAt_mulVec_mlh (hasDerivAt_const (0 : ℝ) (q.1.UQ i * (q.1.UK i)ᵀ))
      (hl' hν q.1.DKV r')
    have e2 := hasDerivAt_mulVec_mlh (hasDerivAt_const (0 : ℝ) (q.1.QR i * K r r')) (hl q.1.KR r')
    have e3 := (hasDerivAt_dotProduct_mlh (hl' hν' q.1.DQ r) (e1.fun_add e2)).const_mul
      (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹
    have e4 : (fun τ : ℝ => mlaScore ν ν' (K r r') i (q + τ • mlaBasisDir q Y) ((v + τ • (v * Y)) r)
        ((v + τ • (v * Y)) r')) = fun τ => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        (ν'.row ((v r + τ • (v * Y) r) ᵥ* (q.1.DQ + τ • -(Y * q.1.DQ))) ⬝ᵥ
          ((q.1.UQ i * (q.1.UK i)ᵀ) *ᵥ ν.row ((v r' + τ • (v * Y) r')
            ᵥ* (q.1.DKV + τ • -(Y * q.1.DKV)))
          + (q.1.QR i * K r r') *ᵥ ((v r' + τ • (v * Y) r')
            ᵥ* (q.1.KR + τ • -(Y * q.1.KR))))) := by
      funext τ
      show _ * (_ ⬝ᵥ (((q.1.UQ i + τ • (0 : Matrix dq dh ℝ))
          * (q.1.UK i + τ • (0 : Matrix dc dh ℝ))ᵀ) *ᵥ _
        + ((q.1.QR i + τ • (0 : Matrix dq dR ℝ)) * K r r'
          * (q.1.KR + τ • -(Y * q.1.KR))ᵀ) *ᵥ _)) = _
      rw [hc, hc, hc, ← mulVec_mulVec _ (q.1.QR i * K r r'), mulVec_transpose]
      rfl
    rw [e4]
    refine e3.congr_deriv ?_
    simp only [zero_dotProduct, zero_mulVec, mulVec_zero, add_zero, dotProduct_zero, mul_zero]
  · -- the values: `ν(b W_DKV) W_UV,i` stays the same, and `W_O,i` moves along `W_O,i Y`
    have e1 := hasDerivAt_vecMul_mlh (hl' hν q.1.DKV t') (hasDerivAt_mul_mlh
      (hasDerivAt_const (0 : ℝ) (q.1.UV i)) (hasDerivAt_line_mlh (headWrite q.2 i)
        (headWrite q.2 i * Y)))
    have e2 : (fun τ : ℝ => mlaVal ν i (q + τ • mlaBasisDir q Y) ((v + τ • (v * Y)) t'))
        = fun τ => ν.row ((v t' + τ • (v * Y) t') ᵥ* (q.1.DKV + τ • -(Y * q.1.DKV)))
          ᵥ* (q.1.UV i * (headWrite q.2 i + τ • (headWrite q.2 i * Y))) := by
      funext τ
      show _ ᵥ* ((q.1.UV i + τ • (0 : Matrix dc dh ℝ)) * _) = _
      rw [hc]
      rfl
    rw [e2]
    refine e1.congr_deriv ?_
    simp only [zero_smul, add_zero, zero_vecMul, zero_add, Matrix.zero_mul]
    rw [mlaVal, vecMul_vecMul, Matrix.mul_assoc]

omit [DecidableEq T] in
/-- **The symmetries of latent attention:** the directions of the maps (i) to (v) of Proposition 1,
and the change of basis (2). -/
theorem hasSymmetries_mla (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν ν' : Normalization) (hν : ν.Pos)
    (hν' : ν'.Pos)
    (h2 : Fintype.card dh ≤ Fintype.card dc) (h3 : Fintype.card dh ≤ Fintype.card dq)
    (h6 : Fintype.card dq ≤ Fintype.card d)
    (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hK : CommutesWith sees K Rot) :
    (mlaSpec d sees H dh dc dq dR K ν ν').HasSymmetries
      (ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
        + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot)) := by
  -- at generic weights five kinds of matrices have independent columns
  have g1 : Generically fun q : MlaWt d H dh dc dq dR => q.1.DKV.rank = Fintype.card dc :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by omega) (fun q => q.1.DKV)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((M, 0, 0, 0, 0, 0, 0), 0), rfl⟩
  have g2 : Generically fun q : MlaWt d H dh dc dq dR => q.1.DQ.rank = Fintype.card dq :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h6 (fun q => q.1.DQ)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, M, 0, 0, 0, 0, 0), 0), rfl⟩
  have g3 : Generically fun q : MlaWt d H dh dc dq dR => q.1.KR.rank = Fintype.card dR :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by omega) (fun q => q.1.KR)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, M, 0, 0, 0, 0), 0), rfl⟩
  have g4 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.UQ i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h3 (fun q => q.1.UQ i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, fun _ => M, 0, 0, 0), 0), rfl⟩
  have g5 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.UV i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h2 (fun q => q.1.UV i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, 0, 0, fun _ => M, 0), 0), rfl⟩
  refine ⟨analyticOnNhd_mlaLayer sees K hν hν', ?_, fun q => ⟨mlaBasisDir q, fun Y v =>
    fderiv_mlaLayer_basis sees K hν hν' q Y v⟩⟩
  refine (g1.and (g2.and (g3.and ((Generically.all g4).and (Generically.all g5))))).mono ?_
  rintro q ⟨e1, e2, e3, e4, e5⟩
  -- the space of the directions of the maps (i) to (v)
  refine ⟨LinearMap.range (mlaDir ν ν' Rot q), ?_, ?_⟩
  · exact ((LinearMap.finrank_range_of_inj (mlaDir_injective ν ν' Rot e1 e2 e3 e4 e5)).trans
      (finrank_mlaLie ν ν' Rot)).ge
  · rintro _ ⟨x, rfl⟩ v
    exact fderiv_mlaLayer_mlaDir sees K hν hν' hR hK q x v

end HyperLatent
