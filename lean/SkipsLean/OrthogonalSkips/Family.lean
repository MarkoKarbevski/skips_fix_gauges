import SkipsLean.Residual.LearnedSkipsConformal
import SkipsLean.Dimension.ExpOrbit
import SkipsLean.Generic.Params

/-!
# Networks with orthogonal learned skips

Papers: Theorem 3.2 (ii) of the skips paper and the theorem "Learned skips reduce to identity skips"
of the extended abstract, for pre-RMSNorm: "part (i) holds when every `A_ℓ` is orthogonal".

The skips `S_1, …, S_L` of a pre-RMSNorm network, `ε ≥ 0`, are parameters that range over the
orthogonal group `O(d)`. The family has `P + L d(d-1)/2` parameters, `P` the number of the weights.

* `orthSkips S Z`, `Z` antisymmetric: the skips `S_ℓ exp(Z_ℓ)`, a chart of `O(d)^L` at `S`. They are
  orthogonal (`orthSkips_mem_orthogonalGroup`), they cover a neighbourhood of `S`
  (`exists_orthSkips_eq`), and their derivative at `Z = 0` is `Z ↦ (S_ℓ Z_ℓ)`, which is injective
  (`hasFDerivAt_orthSkips`).
* `funDimOrthSkips A S θ`: the functional dimension of the family at the weights `θ` and the skips
  `S`, the largest rank over all finite batches of the derivative of the outputs in the weights and
  in this chart (Definition 4.1 of the dimension paper for this family).
* `setOf_eval_orthSkips_eq_range`: the family and the residual networks compute the same functions.
* `funDimOrthSkips_eq_funDim`: the functional dimension at `(θ, S)` is that of the residual network
  with the same function, `θ.cob Λ Λ` with `Λ_ℓ = S_{ℓ+1} ⋯ S_L`. So it holds at almost every `θ`
  for every `S` (`ae_funDimOrthSkips`).

The proof: `(θ, S) ↦ θ.cob Λ Λ` maps the family onto the residual networks and keeps the function,
and it has a smooth right inverse through every point, `η ↦ (η.cob Λ⁻¹ Λ⁻¹, S)`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- **A chart of the orthogonal skips at `S`:** the skips `S_ℓ exp(Z_ℓ)`, `Z_ℓ` antisymmetric. -/
noncomputable def orthSkips (S : Fin L → GL d ℝ) (Z : Fin L → antisymmetric d) :
    Fin L → Matrix d d ℝ :=
  fun ℓ => (S ℓ : Matrix d d ℝ) * NormedSpace.exp (Z ℓ : Matrix d d ℝ)

/-- The skips of the chart are orthogonal. -/
theorem orthSkips_mem_orthogonalGroup {S : Fin L → GL d ℝ}
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (Z : Fin L → antisymmetric d)
    (ℓ : Fin L) : orthSkips S Z ℓ ∈ Matrix.orthogonalGroup d ℝ := by
  -- `exp Z_ℓ` is orthogonal for antisymmetric `Z_ℓ`, and a product of orthogonal matrices is so.
  exact mul_mem (hS ℓ) (exp_mem_orthogonalGroup_of_transpose_eq_neg (Z ℓ).2)

/-- The matrix exponential has a local inverse `g` near `0`, with `g 1 = 0` in the limit. -/
private theorem exists_log_orf : ∃ g : Matrix d d ℝ → Matrix d d ℝ,
    Tendsto g (𝓝 1) (𝓝 0) ∧ (∀ᶠ Y in 𝓝 (0 : Matrix d d ℝ), g (NormedSpace.exp Y) = Y) ∧
      ∀ᶠ M in 𝓝 (1 : Matrix d d ℝ), NormedSpace.exp (g M) = M := by
  have : CompleteSpace (Matrix d d ℝ) := FiniteDimensional.completeSpace ℝ _
  -- the derivative of `exp` at `0` is the identity, so the inverse function theorem applies
  have hf : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
      ((ContinuousLinearEquiv.refl ℝ (Matrix d d ℝ) : Matrix d d ℝ ≃L[ℝ] Matrix d d ℝ) :
        Matrix d d ℝ →L[ℝ] Matrix d d ℝ) 0 := hasStrictFDerivAt_matrix_exp_zero
  have h1 := hf.localInverse_tendsto
  have h2 := hf.eventually_left_inverse
  have h3 := hf.eventually_right_inverse
  simp only [NormedSpace.exp_zero] at h1 h3
  exact ⟨_, h1, h2, h3⟩

/-- If `M` is orthogonal and near `1`, its logarithm is antisymmetric. -/
private theorem log_antisymmetric_orf {g : Matrix d d ℝ → Matrix d d ℝ}
    (h0 : Tendsto g (𝓝 1) (𝓝 0)) (h1 : ∀ᶠ Y in 𝓝 (0 : Matrix d d ℝ), g (NormedSpace.exp Y) = Y)
    (h2 : ∀ᶠ M in 𝓝 (1 : Matrix d d ℝ), NormedSpace.exp (g M) = M) :
    ∀ᶠ M in 𝓝 (1 : Matrix d d ℝ), M ∈ Matrix.orthogonalGroup d ℝ → (g M)ᵀ = -g M := by
  -- `Y = g M`, `Yᵀ` and `-Y` are near `0`, where `g` inverts `exp`
  have ht : Tendsto (fun M => (g M)ᵀ) (𝓝 1) (𝓝 0) := by
    have hc : Continuous fun Y : Matrix d d ℝ => Yᵀ := continuous_id.matrix_transpose
    have h := (hc.tendsto 0).comp h0
    rwa [Matrix.transpose_zero] at h
  have hn : Tendsto (fun M => -g M) (𝓝 1) (𝓝 0) := by
    have h := h0.neg
    rwa [neg_zero] at h
  filter_upwards [h2, ht.eventually h1, hn.eventually h1] with M hM hMt hMn hO
  -- `exp Yᵀ = (exp Y)ᵀ = Mᵀ = M⁻¹ = exp (-Y)`
  have hinv : NormedSpace.exp (-g M) = Mᵀ := by
    have h3 : (expGL (g M) : Matrix d d ℝ) * Mᵀ = 1 := by
      rw [coe_expGL, hM]
      exact (Matrix.mem_orthogonalGroup_iff d ℝ).mp hO
    exact Units.inv_eq_of_mul_eq_one_right h3
  rw [← hMt, ← hMn, hinv, Matrix.exp_transpose, hM]

/-- The chart covers a neighbourhood of `S`: orthogonal skips `S'` near `S` are the skips
`S_ℓ exp(Z_ℓ)` for a small antisymmetric `Z`. -/
theorem exists_orthSkips_eq {S : Fin L → GL d ℝ}
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    {B : Set (Fin L → antisymmetric d)} (hB : B ∈ 𝓝 (0 : Fin L → antisymmetric d)) :
    ∀ᶠ S' in 𝓝 (fun ℓ => (S ℓ : Matrix d d ℝ)),
      (∀ ℓ, S' ℓ ∈ Matrix.orthogonalGroup d ℝ) → ∃ Z ∈ B, orthSkips S Z = S' := by
  obtain ⟨g, h0, h1, h2⟩ := exists_log_orf (d := d)
  -- `B` contains the antisymmetric families in a neighbourhood `B'` of `0` in all families
  have hind : IsInducing fun (Z : Fin L → antisymmetric d) ℓ => (Z ℓ : Matrix d d ℝ) :=
    IsInducing.piMap fun _ => IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at hB
  obtain ⟨B', hB', hBB⟩ := hB
  -- `M_ℓ = S_ℓ⁻¹ S'_ℓ` tends to `1` as `S'` tends to `S`
  have hM : ∀ ℓ, Tendsto (fun S' : Fin L → Matrix d d ℝ => (↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ)
      (𝓝 fun ℓ => (S ℓ : Matrix d d ℝ)) (𝓝 1) := by
    intro ℓ
    have hc : Continuous fun S' : Fin L → Matrix d d ℝ => (↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ :=
      continuous_const.matrix_mul (continuous_apply ℓ)
    have h := hc.tendsto fun ℓ => (S ℓ : Matrix d d ℝ)
    rwa [Units.inv_mul] at h
  -- so `Y_ℓ = g M_ℓ` tends to `0`
  have hY : Tendsto (fun (S' : Fin L → Matrix d d ℝ) ℓ => g ((↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ))
      (𝓝 fun ℓ => (S ℓ : Matrix d d ℝ)) (𝓝 0) :=
    tendsto_pi_nhds.2 fun ℓ => h0.comp (hM ℓ)
  filter_upwards [hY hB', eventually_all.2 fun ℓ => (hM ℓ).eventually h2,
    eventually_all.2 fun ℓ => (hM ℓ).eventually (log_antisymmetric_orf h0 h1 h2)]
    with S' hS'B hexp hanti hO
  -- `M_ℓ` is orthogonal, so `Y_ℓ` is antisymmetric
  have hMO : ∀ ℓ, (↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ ∈ Matrix.orthogonalGroup d ℝ := by
    intro ℓ
    refine mul_mem ?_ (hO ℓ)
    rw [coe_inv_of_mem_orthogonalGroup _ (hS ℓ), Matrix.mem_orthogonalGroup_iff,
      Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' d ℝ).mp (hS ℓ)
  refine ⟨fun ℓ => ⟨g ((↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ), hanti ℓ (hMO ℓ)⟩, hBB hS'B, ?_⟩
  -- `S_ℓ exp Y_ℓ = S_ℓ S_ℓ⁻¹ S'_ℓ = S'_ℓ`
  funext ℓ
  show (S ℓ : Matrix d d ℝ) * NormedSpace.exp (g ((↑(S ℓ)⁻¹ : Matrix d d ℝ) * S' ℓ)) = S' ℓ
  rw [hexp ℓ, Units.mul_inv_cancel_left]

/-- The derivative of the chart at `Z = 0` is `Z ↦ (S_ℓ Z_ℓ)`, and it is injective. -/
theorem hasFDerivAt_orthSkips (S : Fin L → GL d ℝ) :
    ∃ D : (Fin L → antisymmetric d) →L[ℝ] (Fin L → Matrix d d ℝ),
      HasFDerivAt (orthSkips S) D 0 ∧ (∀ Z ℓ, D Z ℓ = (S ℓ : Matrix d d ℝ) * (Z ℓ : Matrix d d ℝ)) ∧
        Function.Injective D := by
  -- the coordinate `Z ↦ Z_ℓ` and the product with `S_ℓ` are linear
  let l : Fin L → (Fin L → antisymmetric d) →L[ℝ] Matrix d d ℝ := fun ℓ =>
    (antisymmetric d).subtypeL.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => antisymmetric d) ℓ)
  let m : Fin L → Matrix d d ℝ →L[ℝ] Matrix d d ℝ := fun ℓ =>
    LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (S ℓ : Matrix d d ℝ))
  refine ⟨ContinuousLinearMap.pi fun ℓ => (m ℓ).comp (l ℓ), ?_, fun Z ℓ => rfl, ?_⟩
  · refine hasFDerivAt_pi.2 fun ℓ => ?_
    have h : HasFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
        (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (l ℓ 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt
    exact (m ℓ).hasFDerivAt.comp 0 (h.comp 0 (l ℓ).hasFDerivAt)
  · intro Z Z' h
    funext ℓ
    refine Subtype.ext ?_
    have hℓ : (S ℓ : Matrix d d ℝ) * (Z ℓ : Matrix d d ℝ) = S ℓ * (Z' ℓ : Matrix d d ℝ) :=
      congrFun h ℓ
    rw [← Units.inv_mul_cancel_left (S ℓ) (Z ℓ : Matrix d d ℝ), hℓ, Units.inv_mul_cancel_left]

/-- **The functional dimension of the network with orthogonal learned skips** at the weights `θ` and
the skips `S`: the largest rank, over all finite batches of inputs, of the derivative of the outputs
in the weights and the skips, where the skips move on the orthogonal group (`orthSkips`). -/
noncomputable def funDimOrthSkips (A : Arch T d L) (S : Fin L → GL d ℝ) (θ : Params A dIn dOut) :
    ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun p : Params A dIn dOut × (Fin L → antisymmetric d) =>
      evalBatch A (orthSkips S p.2) X p.1) (θ, 0)).toLinearMap)}

variable {A : Arch T d L} {ε : ℝ}

omit [Fintype T] [Fintype dOut] in
/-- **The networks with orthogonal learned skips and the residual networks compute the same set of
functions,** under pre-RMSNorm with any `ε`. -/
theorem setOf_eval_orthSkips_eq_range (hA : A.χ = rmsNorm ε) :
    {F : Matrix T dIn ℝ → Matrix T dOut ℝ | ∃ (S : Fin L → GL d ℝ) (θ : Params A dIn dOut),
      (∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) ∧
        F = eval A (fun ℓ => (S ℓ : Matrix d d ℝ)) θ}
      = Set.range fun η : Params A dIn dOut => eval A 1 η := by
  ext F
  constructor
  · -- the network `(θ, S)` has the function of the residual network `θ.cob Λ Λ`
    rintro ⟨S, θ, hS, rfl⟩
    exact ⟨θ.cob (skipProd S) (skipProd S),
      funext fun x => (eval_learned_eq_residual_rmsNorm θ x ε hA S hS).symm⟩
  · -- a residual network is the one with the skips `S_ℓ = 1`
    rintro ⟨η, rfl⟩
    exact ⟨1, η, fun ℓ => one_mem _, rfl⟩

/-! ### The change of variables `(θ, S) ↦ θ.cob Λ Λ` -/

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Two changes of basis in a row are the change of basis by the products. -/
private theorem cob_cob_orf (θ : Params A dIn dOut) (G K G' K' : Fin (L + 1) → GL d ℝ) :
    (θ.cob G K).cob G' K' = θ.cob (G * G') (K * K') := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The change of basis `1` does not move the weights. -/
private theorem cob_one_orf (θ : Params A dIn dOut) :
    θ.cob (1 : Fin (L + 1) → GL d ℝ) 1 = θ := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Pi.one_apply, inv_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]

/-- The change of basis by `(G, K)` as a linear equivalence of the space of weights. -/
private noncomputable def cobEquiv_orf (A : Arch T d L) (dIn dOut : Type*) [Fintype dIn]
    [Fintype dOut] (G K : Fin (L + 1) → GL d ℝ) :
    Params A dIn dOut ≃L[ℝ] Params A dIn dOut :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun θ => θ.cob G K
      invFun := fun θ => θ.cob G⁻¹ K⁻¹
      map_add' := fun θ η => by
        refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
          simp only [Params.cob, Params.add_E, Params.add_read, Params.add_write, Params.add_D,
            Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c θ => by
        refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
          simp only [Params.cob, Params.smul_E, Params.smul_read, Params.smul_write,
            Params.smul_D, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      left_inv := fun θ => by
        show (θ.cob G K).cob G⁻¹ K⁻¹ = θ
        rw [cob_cob_orf, mul_inv_cancel, mul_inv_cancel, cob_one_orf]
      right_inv := fun θ => by
        show (θ.cob G⁻¹ K⁻¹).cob G K = θ
        rw [cob_cob_orf, inv_mul_cancel, inv_mul_cancel, cob_one_orf] }

/-- The skips `S_ℓ exp(Z_ℓ)` as invertible matrices. -/
private noncomputable def orthGL_orf (S : Fin L → GL d ℝ) (Z : Fin L → antisymmetric d) :
    Fin L → GL d ℝ := fun ℓ => S ℓ * expGL (Z ℓ : Matrix d d ℝ)

private theorem coe_orthGL_orf (S : Fin L → GL d ℝ) (Z : Fin L → antisymmetric d) :
    (fun ℓ => (orthGL_orf S Z ℓ : Matrix d d ℝ)) = orthSkips S Z := rfl

private theorem orthGL_zero_orf (S : Fin L → GL d ℝ) : orthGL_orf S 0 = S := by
  funext ℓ
  refine Units.ext ?_
  show (S ℓ : Matrix d d ℝ) * NormedSpace.exp (0 : Matrix d d ℝ) = S ℓ
  rw [NormedSpace.exp_zero, Matrix.mul_one]

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The product of two matrix-valued maps that are differentiable at a point is differentiable
there. -/
private theorem differentiableAt_matMul_orf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.differentiable.differentiableAt.comp x hf).clm_apply hg

/-- The matrices `S_ℓ exp(Z_ℓ)` and their inverses are differentiable in `Z` at `Z = 0`. -/
private theorem differentiableAt_orthGL_orf (S : Fin L → GL d ℝ) (ℓ : Fin L) :
    DifferentiableAt ℝ (fun Z : Fin L → antisymmetric d => (orthGL_orf S Z ℓ : Matrix d d ℝ)) 0 ∧
      DifferentiableAt ℝ
        (fun Z : Fin L → antisymmetric d => (↑(orthGL_orf S Z ℓ)⁻¹ : Matrix d d ℝ)) 0 := by
  -- `Z ↦ Z_ℓ` is linear, and `exp` is differentiable at `0`
  let l : (Fin L → antisymmetric d) →L[ℝ] Matrix d d ℝ :=
    (antisymmetric d).subtypeL.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => antisymmetric d) ℓ)
  have hexp : ∀ l' : (Fin L → antisymmetric d) →L[ℝ] Matrix d d ℝ,
      DifferentiableAt ℝ (fun Z => NormedSpace.exp (l' Z)) 0 := by
    intro l'
    have h : DifferentiableAt ℝ (fun Y : Matrix d d ℝ => NormedSpace.exp Y) (l' 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt.differentiableAt
    exact h.comp 0 l'.differentiableAt
  constructor
  · exact differentiableAt_matMul_orf (differentiableAt_const _) (hexp l)
  · have h := differentiableAt_matMul_orf (hexp (-l))
      (differentiableAt_const (↑(S ℓ)⁻¹ : Matrix d d ℝ))
    have he : (fun Z : Fin L → antisymmetric d => (↑(orthGL_orf S Z ℓ)⁻¹ : Matrix d d ℝ))
        = fun Z => NormedSpace.exp ((-l) Z) * (↑(S ℓ)⁻¹ : Matrix d d ℝ) := by
      funext Z
      simp only [orthGL_orf, _root_.mul_inv_rev, Units.val_mul, coe_expGL_inv]
      rfl
    rw [he]
    exact h

/-- The products `Λ_ℓ(Z)` of the skips `S_ℓ exp(Z_ℓ)` and their inverses are differentiable in `Z`
at `Z = 0`. -/
private theorem differentiableAt_skipProd_orf (S : Fin L → GL d ℝ) (ℓ : Fin (L + 1)) :
    DifferentiableAt ℝ
        (fun Z : Fin L → antisymmetric d => (skipProd (orthGL_orf S Z) ℓ : Matrix d d ℝ)) 0 ∧
      DifferentiableAt ℝ (fun Z : Fin L → antisymmetric d =>
        (↑(skipProd (orthGL_orf S Z) ℓ)⁻¹ : Matrix d d ℝ)) 0 := by
  induction ℓ using Fin.reverseInduction with
  | last =>
    -- `Λ_L = 1`
    simp only [skipProd_last, inv_one, Units.val_one]
    exact ⟨differentiableAt_const _, differentiableAt_const _⟩
  | cast i ih =>
    -- `Λ_{i-1} = S_i exp(Z_i) Λ_i`
    simp only [skipProd_castSucc, _root_.mul_inv_rev, Units.val_mul]
    exact ⟨differentiableAt_matMul_orf (differentiableAt_orthGL_orf S i).1 ih.1,
      differentiableAt_matMul_orf ih.2 (differentiableAt_orthGL_orf S i).2⟩

/-- **The change of variables** `(θ, Z) ↦ θ.cob Λ(Z) Λ(Z)`, `Λ(Z)` the products of the skips
`S_ℓ exp(Z_ℓ)`. -/
private noncomputable def toResidual_orf (S : Fin L → GL d ℝ)
    (p : Params A dIn dOut × (Fin L → antisymmetric d)) : Params A dIn dOut :=
  p.1.cob (skipProd (orthGL_orf S p.2)) (skipProd (orthGL_orf S p.2))

omit [Fintype T] [DecidableEq d] in
/-- A linear function of the weights is differentiable in `(θ, Z)`. -/
private theorem differentiableAt_fst_orf {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F)
    (p₀ : Params A dIn dOut × V) :
    DifferentiableAt ℝ (fun p : Params A dIn dOut × V => l p.1) p₀ :=
  ((LinearMap.toContinuousLinearMap l).comp
    (ContinuousLinearMap.fst ℝ (Params A dIn dOut) V)).differentiableAt

omit [Fintype T] in
/-- The change of variables is differentiable at `(θ, 0)`. -/
private theorem differentiableAt_toResidual_orf (S : Fin L → GL d ℝ) (θ : Params A dIn dOut) :
    DifferentiableAt ℝ (toResidual_orf (A := A) (dIn := dIn) (dOut := dOut) S) (θ, 0) := by
  -- the matrices `Λ_ℓ(Z)` and `Λ_ℓ(Z)⁻¹`, as functions of `(θ, Z)`
  have hP : ∀ ℓ, DifferentiableAt ℝ (fun p : Params A dIn dOut × (Fin L → antisymmetric d) =>
      (skipProd (orthGL_orf S p.2) ℓ : Matrix d d ℝ)) (θ, 0) := by
    intro ℓ
    have h := (differentiableAt_skipProd_orf S ℓ).1
    have hc := h.comp (θ, (0 : Fin L → antisymmetric d))
      (ContinuousLinearMap.snd ℝ (Params A dIn dOut) (Fin L → antisymmetric d)).differentiableAt
    exact hc
  have hR : ∀ ℓ, DifferentiableAt ℝ (fun p : Params A dIn dOut × (Fin L → antisymmetric d) =>
      (↑(skipProd (orthGL_orf S p.2) ℓ)⁻¹ : Matrix d d ℝ)) (θ, 0) := by
    intro ℓ
    have h := (differentiableAt_skipProd_orf S ℓ).2
    have hc := h.comp (θ, (0 : Fin L → antisymmetric d))
      (ContinuousLinearMap.snd ℝ (Params A dIn dOut) (Fin L → antisymmetric d)).differentiableAt
    exact hc
  -- the four components `E Λ_0`, `Λ_{ℓ-1}⁻¹ W_read^ℓ`, `W_write^ℓ Λ_ℓ`, `Λ_L⁻¹ D`
  let e := (Params.linearEquivProd (A := A) (dIn := dIn) (dOut := dOut)).toContinuousLinearEquiv
  have hE := differentiableAt_matMul_orf (differentiableAt_fst_orf
    (F := Matrix dIn d ℝ)
    { toFun := fun θ : Params A dIn dOut => θ.E, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
    (θ, (0 : Fin L → antisymmetric d))) (hP 0)
  have hr := fun ℓ => differentiableAt_matMul_orf (hR ℓ.castSucc) (differentiableAt_fst_orf
    (F := Matrix d (A.r ℓ) ℝ)
    { toFun := fun θ : Params A dIn dOut => θ.read ℓ, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
    (θ, (0 : Fin L → antisymmetric d)))
  have hw := fun ℓ => differentiableAt_matMul_orf (differentiableAt_fst_orf
    (F := Matrix (A.w ℓ) d ℝ)
    { toFun := fun θ : Params A dIn dOut => θ.write ℓ, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
    (θ, (0 : Fin L → antisymmetric d))) (hP ℓ.succ)
  have hD := differentiableAt_matMul_orf (hR (Fin.last L)) (differentiableAt_fst_orf
    (F := Matrix d dOut ℝ)
    { toFun := fun θ : Params A dIn dOut => θ.D, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
    (θ, (0 : Fin L → antisymmetric d)))
  have key := hE.prodMk ((differentiableAt_pi.2 hr).prodMk ((differentiableAt_pi.2 hw).prodMk hD))
  exact e.symm.differentiableAt.comp (θ, (0 : Fin L → antisymmetric d)) key

/-- If `Ψ` is differentiable at `x` and has a continuous linear right inverse `s` with
`s (Ψ x) = x`, the derivatives of `f ∘ Ψ` at `x` and of `f` at `Ψ x` have the same range. -/
private theorem range_fderiv_comp_orf {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : F → H) {Ψ : E → F} {x : E} (hΨ : DifferentiableAt ℝ Ψ x) (s : F →L[ℝ] E)
    (hs : ∀ y, Ψ (s y) = y) (hx : s (Ψ x) = x) :
    LinearMap.range (fderiv ℝ (fun p => f (Ψ p)) x).toLinearMap
      = LinearMap.range (fderiv ℝ f (Ψ x)).toLinearMap := by
  -- `f = (f ∘ Ψ) ∘ s`
  have hfs : f = (fun p => f (Ψ p)) ∘ s := by
    funext y
    exact congrArg f (hs y).symm
  by_cases hf : DifferentiableAt ℝ f (Ψ x)
  · -- each derivative is the other one after a linear map
    have hg : DifferentiableAt ℝ (fun p => f (Ψ p)) (s (Ψ x)) := by
      rw [hx]
      exact hf.comp x hΨ
    have h1 : fderiv ℝ (fun p => f (Ψ p)) x = (fderiv ℝ f (Ψ x)).comp (fderiv ℝ Ψ x) :=
      fderiv_comp x hf hΨ
    have h2 : fderiv ℝ f (Ψ x) = (fderiv ℝ (fun p => f (Ψ p)) x).comp s := by
      have h := fderiv_comp (Ψ x) hg s.differentiableAt
      rw [← hfs, s.fderiv, hx] at h
      exact h
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨fderiv ℝ Ψ x v, (DFunLike.congr_fun h1 v).symm⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨s v, (DFunLike.congr_fun h2 v).symm⟩
  · -- neither map is differentiable, and both derivatives are `0`
    have hg : ¬ DifferentiableAt ℝ (fun p => f (Ψ p)) x := by
      intro hg
      refine hf ?_
      rw [hfs]
      refine DifferentiableAt.comp (Ψ x) ?_ s.differentiableAt
      rw [hx]
      exact hg
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    ext y
    simp

/-- **The functional dimension with orthogonal learned skips is that of the residual network with
the same function,** under pre-RMSNorm with any `ε`: at every `θ` and for all orthogonal `S`. -/
theorem funDimOrthSkips_eq_funDim (hA : A.χ = rmsNorm ε) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (θ : Params A dIn dOut) :
    funDimOrthSkips A S θ = funDim A 1 (θ.cob (skipProd S) (skipProd S)) := by
  -- the right inverse `η ↦ (η.cob Λ⁻¹ Λ⁻¹, 0)`
  let s : Params A dIn dOut →L[ℝ] Params A dIn dOut × (Fin L → antisymmetric d) :=
    (ContinuousLinearMap.inl ℝ (Params A dIn dOut) (Fin L → antisymmetric d)).comp
      (cobEquiv_orf A dIn dOut (skipProd S)⁻¹ (skipProd S)⁻¹ :
        Params A dIn dOut →L[ℝ] Params A dIn dOut)
  have hΨ0 : ∀ η : Params A dIn dOut, toResidual_orf S (η, 0)
      = η.cob (skipProd S) (skipProd S) := by
    intro η
    simp only [toResidual_orf, orthGL_zero_orf]
  have hs : ∀ η, toResidual_orf S (s η) = η := by
    intro η
    show toResidual_orf S (η.cob (skipProd S)⁻¹ (skipProd S)⁻¹, 0) = η
    rw [hΨ0, cob_cob_orf, inv_mul_cancel, cob_one_orf]
  have hx : s (toResidual_orf S (θ, 0)) = (θ, 0) := by
    rw [hΨ0]
    show ((θ.cob (skipProd S) (skipProd S)).cob (skipProd S)⁻¹ (skipProd S)⁻¹, 0) = (θ, 0)
    rw [cob_cob_orf, mul_inv_cancel, cob_one_orf]
  -- on every batch the two Jacobians have the same range
  have key : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun p : Params A dIn dOut × (Fin L → antisymmetric d) =>
        evalBatch A (orthSkips S p.2) X p.1) (θ, 0)).toLinearMap)
      = jacobianRank A 1 X (θ.cob (skipProd S) (skipProd S)) := by
    intro n X
    -- the network `(θ, S exp Z)` has the function of the residual network `θ.cob Λ(Z) Λ(Z)`
    have hfun : (fun p : Params A dIn dOut × (Fin L → antisymmetric d) =>
        evalBatch A (orthSkips S p.2) X p.1)
        = fun p => evalBatch A 1 X (toResidual_orf S p) := by
      funext p i
      exact eval_learned_eq_residual_rmsNorm p.1 (X i) ε hA (orthGL_orf S p.2)
        fun ℓ => orthSkips_mem_orthogonalGroup hS p.2 ℓ
    have hr := range_fderiv_comp_orf (evalBatch A 1 X) (differentiableAt_toResidual_orf S θ) s hs
      hx
    rw [hΨ0] at hr
    rw [hfun]
    exact congrArg (fun V : Submodule ℝ (Fin n → Matrix T dOut ℝ) => Module.finrank ℝ V) hr
  simp only [funDimOrthSkips, funDim, key]

omit [Fintype T] in
/-- What holds at almost all weights holds after a fixed change of basis at almost all weights:
the change of basis is a linear equivalence, which keeps the null sets. -/
private theorem ae_cob_orf (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (G K : Fin (L + 1) → GL d ℝ) {P : Params A dIn dOut → Prop} (h : ∀ᵐ η ∂μ, P η) :
    ∀ᵐ θ ∂μ, P (θ.cob G K) := by
  let e := cobEquiv_orf A dIn dOut G K
  have hac : μ.map e ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact ae_of_ae_map e.continuous.measurable.aemeasurable (hac.ae_le h)

/-- What holds for the functional dimension of the residual networks at almost all weights holds,
for all orthogonal skips `S`, for the one of the family at almost all weights. -/
theorem ae_funDimOrthSkips (hA : A.χ = rmsNorm ε) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {p : ℕ → Prop} (h : ∀ᵐ η ∂μ, p (funDim A 1 η)) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, p (funDimOrthSkips A S θ) := by
  filter_upwards [ae_cob_orf μ (skipProd S) (skipProd S) h] with θ hθ
  rw [funDimOrthSkips_eq_funDim hA S hS θ]
  exact hθ

end Skips
