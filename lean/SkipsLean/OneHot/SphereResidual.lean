import SkipsLean.OneHot.FirstBlock
import SkipsLean.OneHot.Table
import SkipsLean.OneHot.WordWeights
import SkipsLean.OneHot.CoreSphereResidual

/-!
# One choice of the weights for one-hot inputs: `ε = 0`, with identity skips

Paper (extended abstract): the appendix on language models. As `OneHot/Exact.lean`, under
pre-RMSNorm with `ε = 0` and with identity skips. The writes of the blocks after the first one are
multiplied by a small number `τ`. In the limit these blocks read `N_0(h_1)`, and what they leave
are the directions `sphereDirs` of the proof for real inputs (`ResidualZero/Defs.lean`).
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

/-! ### Rows and RMSNorm with `ε = 0` -/

section Rows

variable {d dOut : Type*} [Fintype d]

/-- `1 / ρ` for a row `u`, with `ρ = |u| / √d`. -/
private noncomputable def ri_spr (u : d → ℝ) : ℝ :=
  (Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)))⁻¹

/-- The derivative of `rmsRow 0` at `u` along `x`. -/
private noncomputable def dn_spr (u x : d → ℝ) : d → ℝ :=
  ri_spr u • x - ((u ⬝ᵥ x) / (Fintype.card d : ℝ) * ri_spr u ^ 3) • u

private theorem rmsRow_eq_spr (u : d → ℝ) : rmsRow 0 u = ri_spr u • u := by
  rw [rmsRow, add_zero, ri_spr]

private theorem dot_pos_spr {u : d → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (u j))
    (fun h => hu (dotProduct_self_eq_zero.1 h.symm))

private theorem card_pos_spr {u : d → ℝ} (hu : u ≠ 0) : (0 : ℝ) < Fintype.card d := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hu
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)

private theorem ri_pos_spr {u : d → ℝ} (hu : u ≠ 0) : 0 < ri_spr u :=
  inv_pos.2 (Real.sqrt_pos.2 (div_pos (dot_pos_spr hu) (card_pos_spr hu)))

private theorem ri_sq_spr {u : d → ℝ} (hu : u ≠ 0) :
    (u ⬝ᵥ u) * ri_spr u ^ 2 = Fintype.card d := by
  have h1 := dot_pos_spr hu
  have h2 := card_pos_spr hu
  rw [ri_spr, inv_pow, Real.sq_sqrt (div_pos h1 h2).le]
  field_simp

private theorem rmsRow_ne_zero_spr {u : d → ℝ} (hu : u ≠ 0) : rmsRow 0 u ≠ 0 := by
  rw [rmsRow_eq_spr]
  exact smul_ne_zero (ri_pos_spr hu).ne' hu

/-- `N_0` forgets a positive scale. -/
private theorem rmsRow_smul_spr {c : ℝ} (hc : 0 < c) (u : d → ℝ) :
    rmsRow 0 (c • u) = rmsRow 0 u := by
  unfold rmsRow
  have hs : Real.sqrt ((c • u ⬝ᵥ c • u) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ) + 0) := by
    have : (c • u ⬝ᵥ c • u) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((u ⬝ᵥ u) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- One row of the derivative of `rmsNorm 0`. -/
private theorem fderiv_rmsNorm_row_spr {T : Type*} [Fintype T] (h U : Matrix T d ℝ)
    (hh : ∀ t, h t ≠ 0) (t : T) :
    fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) h U t = dn_spr (h t) (U t) :=
  congrFun (fderiv_rmsNorm_zero_apply h U hh) t

private theorem analyticAt_rmsRow_spr {u : d → ℝ} (hu : u ≠ 0) :
    AnalyticAt ℝ (rmsRow 0 : (d → ℝ) → d → ℝ) u := by
  have h0 : AnalyticAt ℝ (fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ)) u :=
    analyticAt_pi_iff.2 fun _ => analyticAt_id
  have h1 : AnalyticAt ℝ
      (fun w : d → ℝ => rmsNorm 0 (Matrix.of fun _ => w : Matrix Unit d ℝ)) u :=
    AnalyticAt.comp (g := rmsNorm 0)
      (f := fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ))
      (analyticAt_rmsNorm_zero (T := Unit) (Matrix.of fun _ => u) fun _ => hu) h0
  exact analyticAt_pi_iff.1 h1 ()

/-- The derivative of `rmsRow 0`. -/
private theorem fderiv_rmsRow_spr {u : d → ℝ} (hu : u ≠ 0) (x : d → ℝ) :
    fderiv ℝ (rmsRow 0 : (d → ℝ) → d → ℝ) u x = dn_spr u x := by
  let l : (d → ℝ) →L[ℝ] Matrix Unit d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun _ => x, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have hl : ∀ t : Unit, l u t ≠ 0 := fun _ => hu
  have h1 : HasFDerivAt (rmsNorm 0 : Matrix Unit d ℝ → Matrix Unit d ℝ)
      (fderiv ℝ (rmsNorm 0) (l u)) (l u) :=
    (analyticAt_rmsNorm_zero (l u) hl).differentiableAt.hasFDerivAt
  have h2 := h1.comp u l.hasFDerivAt
  have h3 := (hasFDerivAt_pi'.1 h2) ()
  have h4 : HasFDerivAt (rmsRow 0 : (d → ℝ) → d → ℝ) _ u := h3
  rw [h4.fderiv]
  exact fderiv_rmsNorm_row_spr (l u) (l x) hl ()

private theorem dn_add_spr (u x y : d → ℝ) : dn_spr u (x + y) = dn_spr u x + dn_spr u y := by
  ext i
  simp only [dn_spr, dotProduct_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dn_smul_spr (u : d → ℝ) (c : ℝ) (x : d → ℝ) :
    dn_spr u (c • x) = c • dn_spr u x := by
  ext i
  simp only [dn_spr, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dn_self_spr {u : d → ℝ} (hu : u ≠ 0) : dn_spr u u = 0 := by
  have h1 := ri_sq_spr hu
  have h2 := (card_pos_spr hu).ne'
  ext i
  simp only [dn_spr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h3 : (u ⬝ᵥ u) / (Fintype.card d : ℝ) * ri_spr u ^ 3 = ri_spr u := by
    rw [div_mul_eq_mul_div, div_eq_iff h2]
    linear_combination ri_spr u * h1
  rw [h3]
  ring

private theorem dot_dn_spr {u : d → ℝ} (hu : u ≠ 0) (x : d → ℝ) : u ⬝ᵥ dn_spr u x = 0 := by
  have h1 := ri_sq_spr hu
  have h2 := (card_pos_spr hu).ne'
  simp only [dn_spr, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h3 : (u ⬝ᵥ x) / (Fintype.card d : ℝ) * ri_spr u ^ 3 * (u ⬝ᵥ u) = ri_spr u * (u ⬝ᵥ x) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h2]
    linear_combination (u ⬝ᵥ x) * ri_spr u * h1
  rw [h3, sub_self]

/-- A row is its part along `u` plus `ρ` times the derivative of `N_0` along it. -/
private theorem decomp_dn_spr {u : d → ℝ} (hu : u ≠ 0) (x : d → ℝ) :
    x = ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u + (ri_spr u)⁻¹ • dn_spr u x := by
  have h1 := ri_sq_spr hu
  have h2 := (card_pos_spr hu).ne'
  have h3 := (dot_pos_spr hu).ne'
  have h4 := (ri_pos_spr hu).ne'
  ext i
  simp only [dn_spr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h1]
  field_simp
  ring

/-- `dn u x = 0` only for the multiples of `u`. -/
private theorem dn_eq_zero_iff_spr {u : d → ℝ} (hu : u ≠ 0) (x : d → ℝ) :
    dn_spr u x = 0 ↔ ∃ a : ℝ, x = a • u := by
  constructor
  · intro h
    refine ⟨(u ⬝ᵥ x) / (u ⬝ᵥ u), ?_⟩
    have h1 := decomp_dn_spr hu x
    rwa [h, smul_zero, add_zero] at h1
  · rintro ⟨a, rfl⟩
    rw [dn_smul_spr, dn_self_spr hu, smul_zero]

/-- On rows orthogonal to `u` the derivative of `N_0` is the factor `1 / ρ`. -/
private theorem dn_of_dot_spr {u : d → ℝ} (x : d → ℝ) (h : u ⬝ᵥ x = 0) :
    dn_spr u x = ri_spr u • x := by
  rw [dn_spr, h, zero_div, zero_mul, zero_smul, sub_zero]

/-- The matrix that puts the coordinates of a row at the places `ι`. -/
private def sel_spr [DecidableEq dOut] (ι : d ↪ dOut) : Matrix d dOut ℝ :=
  Matrix.of fun i b => if b = ι i then 1 else 0

private theorem vecMul_sel_spr [DecidableEq dOut] (ι : d ↪ dOut) (x : d → ℝ) (j : d) :
    (x ᵥ* sel_spr ι) (ι j) = x j := by
  classical
  simp only [vecMul, dotProduct, sel_spr, Matrix.of_apply, ι.injective.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem vecMul_sel_ne_spr [DecidableEq dOut] (ι : d ↪ dOut) (x : d → ℝ) {b : dOut}
    (hb : ∀ j, b ≠ ι j) : (x ᵥ* sel_spr ι) b = 0 := by
  simp only [vecMul, dotProduct, sel_spr, Matrix.of_apply, hb, ite_false, mul_zero,
    Finset.sum_const_zero]

/-- The condition on one row `v` of `h_1` that moves along `k`, when the readout `D₀` moves along
`Dd`. It is `|v|² ρ` times the row of `𝐃N_0(h_1)[k] D₀ + N_0(h_1) Dd`, a polynomial in `v`. -/
private def rowCond_spr (D₀ Dd : Matrix d dOut ℝ) (v k : d → ℝ) : dOut → ℝ :=
  (v ⬝ᵥ v) • (k ᵥ* D₀ + v ᵥ* Dd) - (v ⬝ᵥ k) • (v ᵥ* D₀)

private theorem rowCond_of_net_spr (D₀ Dd : Matrix d dOut ℝ) {v : d → ℝ} (hv : v ≠ 0)
    (k : d → ℝ) (h : dn_spr v k ᵥ* D₀ + rmsRow 0 v ᵥ* Dd = 0) : rowCond_spr D₀ Dd v k = 0 := by
  have h1 := ri_sq_spr hv
  have h2 := (card_pos_spr hv).ne'
  have h4 := (ri_pos_spr hv).ne'
  have h3 : (v ⬝ᵥ v) * ((v ⬝ᵥ k) / (Fintype.card d : ℝ) * ri_spr v ^ 3)
      = ri_spr v * (v ⬝ᵥ k) := by
    rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff h2]
    linear_combination (v ⬝ᵥ k) * ri_spr v * h1
  ext b
  have e := congrFun h b
  simp only [dn_spr, rmsRow_eq_spr, sub_vecMul, smul_vecMul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  simp only [rowCond_spr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine (mul_eq_zero.1 (?_ : ri_spr v * _ = 0)).resolve_left h4
  linear_combination (v ⬝ᵥ v) * e + (v ᵥ* D₀) b * h3

/-- What the condition on one row says. -/
private theorem of_rowCond_spr [DecidableEq dOut] (ι : d ↪ dOut) (Dd : Matrix d dOut ℝ)
    {v : d → ℝ} (hv : v ≠ 0) {k : d → ℝ} (h : rowCond_spr (sel_spr ι) Dd v k = 0) :
    (∃ a : ℝ, k + v ᵥ* Dd.submatrix id ι = a • v) ∧
      (v ᵥ* Dd.submatrix id ι) ⬝ᵥ v = 0 ∧ ∀ b, (∀ j, b ≠ ι j) → (v ᵥ* Dd) b = 0 := by
  have h3 := (dot_pos_spr hv).ne'
  have h1 : (v ⬝ᵥ v) • (k + v ᵥ* Dd.submatrix id ι) = (v ⬝ᵥ k) • v := by
    ext j
    have e := congrFun h (ι j)
    simp only [rowCond_spr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      vecMul_sel_spr] at e
    have e2 : (v ᵥ* Dd.submatrix id ι) j = (v ᵥ* Dd) (ι j) := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e2]
    linear_combination e
  refine ⟨⟨(v ⬝ᵥ k) / (v ⬝ᵥ v), ?_⟩, ?_, fun b hb => ?_⟩
  · rw [div_eq_inv_mul, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ h3, one_smul]
  · have e := congrArg (fun x => x ⬝ᵥ v) h1
    simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at e
    have e3 : (v ⬝ᵥ v) * ((v ᵥ* Dd.submatrix id ι) ⬝ᵥ v) = 0 := by
      rw [dotProduct_comm k v] at e
      linear_combination e
    exact (mul_eq_zero.1 e3).resolve_left h3
  · have e := congrFun h b
    simp only [rowCond_spr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      vecMul_sel_ne_spr ι _ hb, zero_add, mul_zero, sub_zero] at e
    exact (mul_eq_zero.1 e).resolve_left h3

end Rows

/-! ### The network with small writes after the first block

Copies of private helpers of `Residual/SmallWritesRMSZero.lean`, then the limit of the Jacobian on
all contexts. -/

section Calculus

open Filter Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- Matrix multiplication as a continuous bilinear map. -/
private noncomputable def mulB_spr (m n p : Type*) [Fintype m] [Fintype n] [Fintype p] :
    Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
        Matrix.mul_add (fun c a b => Matrix.mul_smul a c b))

/-- The product rule for matrix-valued maps. -/
private theorem hasFDerivAt_mul_spr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    ∃ h' : E →L[ℝ] Matrix m p ℝ, HasFDerivAt (fun z => f z * g z) h' y ∧
      ∀ v, h' v = f' v * g y + f y * g' v := by
  have h := (mulB_spr m n p).hasFDerivAt_of_bilinear hf hg
  refine ⟨_, h, fun v => ?_⟩
  show f y * g' v + f' v * g y = _
  exact add_comm _ _

/-- The product rule for matrix-valued maps of a real number. -/
private theorem hasDerivAt_mul_spr {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ}
    {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun z => f z * g z) (f' * g s + f s * g') s := by
  obtain ⟨h', hh, hv⟩ := hasFDerivAt_mul_spr hf.hasFDerivAt hg.hasFDerivAt
  refine hh.hasDerivAt.congr_deriv ?_
  rw [hv, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.toSpanSingleton_apply_one]

/-- The product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_spr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  have hB : (fun y => f y * g y) = fun y => mulB_spr m n p (f y) (g y) := rfl
  rw [hB]
  exact ((mulB_spr m n p).analyticAt_bilinear (f y, g y)).comp₂ hf hg

/-- `y ↦ y M`, as a continuous linear map. -/
private noncomputable def mulRightCLM_spr {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * M, map_add' := fun X Y => Matrix.add_mul X Y M,
      map_smul' := fun c X => Matrix.smul_mul c X M }

variable (A : Arch T d L)

/-- The embedding, as a continuous linear map of the parameters. -/
private noncomputable def clmE_spr : Params A dIn dOut →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The readout, as a continuous linear map of the parameters. -/
private noncomputable def clmD_spr : Params A dIn dOut →L[ℝ] Matrix d dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The read of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmRead_spr (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix d (A.r ℓ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The write of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmWrite_spr (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix (A.w ℓ) d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Under pre-RMSNorm with `ε = 0`, for analytic blocks, the hidden states at `x` are analytic in
the parameters at `θ₀` if none of them has a zero row at `θ₀`. -/
private theorem analyticAt_hidden_spr (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ₀ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ k t, hidden A 1 θ₀ x k t ≠ 0) (k : Fin (L + 1)) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ := by
  have hE : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.E) θ₀ :=
    (clmE_spr A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have hr : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.read ℓ) θ₀ := fun ℓ =>
    (clmRead_spr A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  have hw : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.write ℓ) θ₀ := fun ℓ =>
    (clmWrite_spr A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  have hN : ∀ k, AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 1 θ' x k)) θ₀ := by
    intro k hk
    rw [hA]
    exact (analyticAt_rmsNorm_zero _ (h k)).comp
      (f := fun θ' : Params A dIn dOut => hidden A 1 θ' x k) hk
  induction k using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_spr analyticAt_const hE
  | succ k ih =>
    simp only [hidden_succ]
    exact (analyticAt_matMul_spr ih analyticAt_const).add
      (analyticAt_matMul_spr ((hf k _ (Set.mem_univ _)).comp
        (analyticAt_matMul_spr (hN _ ih) (hr k))) (hw k))

/-- The output at `x` is analytic in the parameters where no hidden state has a zero row. -/
private theorem analyticAt_eval_spr (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ₀ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ k t, hidden A 1 θ₀ x k t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A 1 θ' x) θ₀ := by
  have hD : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.D) θ₀ :=
    (clmD_spr A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have h1 : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 1 θ' x (Fin.last L))) θ₀ := by
    rw [hA]
    exact (analyticAt_rmsNorm_zero _ (h _)).comp
      (f := fun θ' : Params A dIn dOut => hidden A 1 θ' x (Fin.last L))
      (analyticAt_hidden_spr A hA hf θ₀ x h _)
  simp only [eval]
  exact analyticAt_matMul_spr h1 hD

variable (θ : Params A dIn dOut)

omit [Fintype T] [Fintype dOut] in
/-- The residual step at `θ_τ`. -/
private theorem hidden_smallWrites_succ_spr (x : Matrix T dIn ℝ) (τ : ℝ) (k : Fin L) :
    hidden A 1 (θ.smallWrites τ) x k.succ = hidden A 1 (θ.smallWrites τ) x k.castSucc
      + τ • (A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) := by
  have h1 : (θ.smallWrites τ).read k = θ.read k := rfl
  have h2 : (θ.smallWrites τ).write k = τ • θ.write k := rfl
  rw [hidden_succ, Pi.one_apply, Matrix.mul_one, h1, h2, Matrix.mul_smul]

omit [Fintype T] [Fintype dOut] in
/-- At `τ = 0` every hidden state is `x E`. -/
private theorem hidden_smallWrites_zero_spr (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    hidden A 1 (θ.smallWrites 0) x k = x * θ.E := by
  induction k using Fin.induction with
  | zero => rw [hidden_zero]; rfl
  | succ k ih => rw [hidden_smallWrites_succ_spr A θ, ih, zero_smul, add_zero]

/-- The derivative at `0` of `τ ↦ τ g(τ)`, for `g` continuous at `0`, is `g(0)`. -/
private theorem hasDerivAt_smul_self_spr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContinuousAt g 0) : HasDerivAt (fun τ : ℝ => τ • g τ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Tendsto.congr' ?_ (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- A sum over the blocks before `k + 1` is the sum over the blocks before `k` plus the term of
block `k`. -/
private theorem sum_ite_lt_succ_spr {M : Type*} [AddCommMonoid M] {m : ℕ} (a : Fin m → M)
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
/-- The derivative at `τ = 0` of the hidden state `h_k` at `θ_τ`. -/
private theorem hasDerivAt_hidden_smallWrites_spr (x : Matrix T dIn ℝ)
    (hχ : ContinuousAt A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) (k : Fin (L + 1)) :
    HasDerivAt (fun τ : ℝ => hidden A 1 (θ.smallWrites τ) x k)
      (∑ ℓ : Fin L, if (ℓ : ℕ) < (k : ℕ)
        then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0) 0 := by
  induction k using Fin.induction with
  | zero =>
    have h0 : ∀ τ : ℝ, (θ.smallWrites τ).E = θ.E := fun _ => rfl
    simp only [hidden_zero, h0, Fin.val_zero, Nat.not_lt_zero, ite_false,
      Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    simp only [hidden_smallWrites_succ_spr A θ]
    have hχk : ContinuousAt (fun τ : ℝ => A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc)) 0 :=
      ContinuousAt.comp_of_eq hχ ih.continuousAt (hidden_smallWrites_zero_spr A θ x _)
    have hg : ContinuousAt (fun τ : ℝ =>
        A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) 0 := by
      have h1 : Continuous fun M : Matrix T d ℝ => A.f k (M * θ.read k) * θ.write k :=
        ((hf k).comp (continuous_id.matrix_mul continuous_const)).matrix_mul continuous_const
      exact h1.continuousAt.comp hχk
    have h2 := ih.add (hasDerivAt_smul_self_spr hg)
    have hv : (∑ ℓ : Fin L, if (ℓ : ℕ) < (k.castSucc : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        + A.f k (A.χ (hidden A 1 (θ.smallWrites 0) x k.castSucc) * θ.read k) * θ.write k
        = ∑ ℓ : Fin L, if (ℓ : ℕ) < (k.succ : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0 := by
      rw [hidden_smallWrites_zero_spr A θ, Fin.val_succ, Fin.val_castSucc]
      exact (sum_ite_lt_succ_spr (fun ℓ => A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) k).symm
    rw [hv] at h2
    exact h2

/-- The term of order `τ` of the output at `θ_τ`, when `χ` is differentiable at `x E`. -/
private theorem hasDerivAt_eval_smallWrites_spr (x : Matrix T dIn ℝ)
    (hχ : DifferentiableAt ℝ A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) :
    HasDerivAt (fun τ : ℝ => eval A 1 (θ.smallWrites τ) x)
      (fderiv ℝ A.χ (x * θ.E) (∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) * θ.D) 0 := by
  have hL := hasDerivAt_hidden_smallWrites_spr A θ x hχ.continuousAt hf (Fin.last L)
  have hsum : (∑ ℓ : Fin L, if (ℓ : ℕ) < ((Fin.last L : Fin (L + 1)) : ℕ)
      then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        = ∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ :=
    Finset.sum_congr rfl fun ℓ _ => by simp only [Fin.val_last, ℓ.isLt, ↓reduceIte]
  rw [hsum] at hL
  have h1 := hχ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL
    (hidden_smallWrites_zero_spr A θ x (Fin.last L)).symm
  have hc := (mulRightCLM_spr (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h2 : ∀ τ : ℝ, (θ.smallWrites τ).D = θ.D := fun _ => rfl
  simp only [eval, h2]
  exact hc

omit [DecidableEq d] in
/-- Along a line in the read and the write of block `ℓ`, at a fixed input `n`. -/
private theorem hasDerivAt_block_line_spr (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (n : Matrix T d ℝ) (ℓ : Fin L) (R R' : Matrix d (A.r ℓ) ℝ) (W W' : Matrix (A.w ℓ) d ℝ) :
    HasDerivAt (fun s : ℝ => A.f ℓ (n * (R + s • R')) * (W + s • W'))
      (fderiv ℝ (A.f ℓ) (n * R) (n * R') * W + A.f ℓ (n * R) * W') 0 := by
  have hR : HasDerivAt (fun s : ℝ => R + s • R') ((1 : ℝ) • R') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const R').const_add R
  have hW : HasDerivAt (fun s : ℝ => W + s • W') ((1 : ℝ) • W') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const W').const_add W
  have hnR : HasDerivAt (fun s : ℝ => n * (R + s • R')) (n * R') 0 := by
    refine (hasDerivAt_mul_spr (hasDerivAt_const (0 : ℝ) n) hR).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, one_smul]
  have hfl : HasFDerivAt (A.f ℓ) (fderiv ℝ (A.f ℓ) (n * R)) (n * R) := (hf ℓ _).hasFDerivAt
  have hc := hfl.comp_hasDerivAt_of_eq (0 : ℝ) hnR (by rw [zero_smul, add_zero])
  have hp := hasDerivAt_mul_spr hc hW
  refine hp.congr_deriv ?_
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul]
  rfl

/-- If `(τ, θ') ↦ G τ θ'` is `C²` at `(0, θ)`, then `θ' ↦ ∂_τ G(0, θ')` is differentiable at `θ`. -/
private theorem differentiableAt_deriv_spr {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : ℝ → P → Y) (θ : P)
    (hG : ContDiffAt ℝ 2 (fun p : ℝ × P => G p.1 p.2) ((0 : ℝ), θ)) :
    DifferentiableAt ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ := by
  set F : ℝ × P → Y := fun p => G p.1 p.2 with hF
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
  have hA1 : ContDiffAt ℝ 1 (fderiv ℝ F) ((0 : ℝ), θ) := hG.fderiv_right (by norm_num)
  have hd := (hA1.differentiableAt (by norm_num)).comp θ
    ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hd.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq h2.symm

/-- The derivative of a differentiable map along `v` is the derivative at `0` of the map on the
line `s ↦ θ + s v`. -/
private theorem fderiv_apply_eq_of_line_spr {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : P → Y} {θ v : P} {y : Y}
    (hΦ : DifferentiableAt ℝ Φ θ) (hl : HasDerivAt (fun s : ℝ => Φ (θ + s • v)) y 0) :
    fderiv ℝ Φ θ v = y := by
  have hline : HasDerivAt (fun s : ℝ => θ + s • v) ((1 : ℝ) • v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ
  have hc := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by rw [zero_smul, add_zero])
  rw [one_smul] at hc
  exact hc.unique hl

end Calculus

section Net

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] {V : Type} [Fintype V] [DecidableEq V]

/-- `0` at the first block and `1` at the later ones. -/
private def cut_spr (ℓ : Fin (L + 1)) : ℝ := if ℓ = 0 then 0 else 1

private theorem cut_zero_spr : cut_spr (0 : Fin (L + 1)) = 0 := ite_eq_left rfl

private theorem cut_succ_spr (ℓ : Fin L) : cut_spr ℓ.succ = 1 := ite_eq_right (Fin.succ_ne_zero ℓ)

variable (A : Arch T d (L + 1))

/-- The writes of the later blocks. -/
private def linLW_spr : Params A V dOut →ₗ[ℝ] Params A V dOut where
  toFun η := ⟨0, fun _ => 0, fun ℓ => cut_spr ℓ • η.write ℓ, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => (add_zero 0).symm)
    (fun _ => smul_add _ _ _) (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => (smul_zero c).symm)
    (fun _ => smul_comm _ _ _) (smul_zero c).symm

/-- The reads and the writes of the later blocks. -/
private def linPi_spr : Params A V dOut →ₗ[ℝ] Params A V dOut where
  toFun η := ⟨0, fun ℓ => cut_spr ℓ • η.read ℓ, fun ℓ => cut_spr ℓ • η.write ℓ, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => smul_add _ _ _)
    (fun _ => smul_add _ _ _) (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => smul_comm _ _ _)
    (fun _ => smul_comm _ _ _) (smul_zero c).symm

/-- The weights with the writes of the later blocks times `τ`. -/
private def small_spr (τ : ℝ) : Params A V dOut →ₗ[ℝ] Params A V dOut where
  toFun η := ⟨η.E, η.read, fun ℓ => (1 - cut_spr ℓ + τ * cut_spr ℓ) • η.write ℓ, η.D⟩
  map_add' _ _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_add _ _ _) rfl
  map_smul' _ _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_comm _ _ _) rfl

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [Fintype dOut] [Fintype V]
  [DecidableEq V] in
private theorem small_eq_spr (τ : ℝ) (η : Params A V dOut) :
    small_spr A τ η = (η - linLW_spr A η) + τ • linLW_spr A η := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · show η.E = η.E - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show η.read ℓ = η.read ℓ - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show (1 - cut_spr ℓ + τ * cut_spr ℓ) • η.write ℓ
      = η.write ℓ - cut_spr ℓ • η.write ℓ + τ • cut_spr ℓ • η.write ℓ
    rw [add_smul, sub_smul, one_smul, mul_smul]
  · show η.D = η.D - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]

/-- The rows of the words of the context `c`, as a linear map of the weights. -/
private noncomputable def rowsCLM_spr (c : T → V) : Params A V dOut →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => Matrix.of fun t => θ'.E (c t), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }

/-- The hidden state `h_1` in the context `c`, as a function of the weights. -/
private noncomputable def hOneP_spr (c : T → V) (θ' : Params A V dOut) : Matrix T d ℝ :=
  rowsCLM_spr A c θ' + A.f 0 (rmsNorm 0 (rowsCLM_spr A c θ') * θ'.read 0) * θ'.write 0

/-- The network after the first block with the embedding `h_1` and the input `1`. -/
private noncomputable def tailP_spr (c : T → V) (θ' : Params A V dOut) : Params A.tail T dOut :=
  ⟨hOneP_spr A c θ', fun ℓ => θ'.read ℓ.succ, fun ℓ => θ'.write ℓ.succ, θ'.D⟩

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] in
/-- The rows of the input `oneHot c`. -/
private theorem oneHot_mul_spr (c : T → V) (E : Matrix V d ℝ) :
    oneHot c * E = Matrix.of fun t => E (c t) := by
  ext t j
  simp only [oneHot, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The network with small later writes, by the network after the first block. -/
private theorem eval_small_spr (hA : A.χ = rmsNorm 0) (c : T → V) (τ : ℝ)
    (θ' : Params A V dOut) :
    eval A 1 (small_spr A τ θ') (oneHot c)
      = eval A.tail 1 ((tailP_spr A c θ').smallWrites τ) (1 : Matrix T T ℝ) := by
  have h1 := eval_oneHot A 1 (small_spr A τ θ') c (h := rowsCLM_spr A c θ') rfl
  rw [h1, eval_eq_suffix_zero, hA]
  have h2 : (small_spr A τ θ').write 0 = θ'.write 0 := by
    show (1 - cut_spr 0 + τ * cut_spr 0) • θ'.write 0 = θ'.write 0
    rw [cut_zero_spr, mul_zero, sub_zero, add_zero, one_smul]
  have h3 : ∀ ℓ : Fin L, (small_spr A τ θ').write ℓ.succ = τ • θ'.write ℓ.succ := fun ℓ => by
    show (1 - cut_spr ℓ.succ + τ * cut_spr ℓ.succ) • θ'.write ℓ.succ = τ • θ'.write ℓ.succ
    rw [cut_succ_spr, mul_one, sub_self, zero_add]
  have h4 : (small_spr A τ θ').tail
      = ⟨0, fun ℓ => θ'.read ℓ.succ, fun ℓ => τ • θ'.write ℓ.succ, θ'.D⟩ :=
    Params.ext' rfl (fun _ => rfl) (fun ℓ => h3 ℓ) rfl
  have h5 : (1 : Fin (L + 1) → Matrix d d ℝ) 0 = 1 := rfl
  have h6 : (1 : Matrix T T ℝ) * ((tailP_spr A c θ').smallWrites τ).E = hOneP_spr A c θ' :=
    Matrix.one_mul _
  rw [h2, h4, h5, Matrix.mul_one, h6]
  rfl

omit [Fintype T] [DecidableEq T] in
/-- The hidden states at `τ = 0`: `h_0` and then always `h_1`. -/
private theorem hidden_small_zero_spr (hA : A.χ = rmsNorm 0) (c : T → V) (θ' : Params A V dOut)
    (k : Fin (L + 1 + 1)) :
    (k = 0 → hidden A 1 (small_spr A 0 θ') (oneHot c) k = rowsCLM_spr A c θ') ∧
      (k ≠ 0 → hidden A 1 (small_spr A 0 θ') (oneHot c) k = hOneP_spr A c θ') := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [hidden_zero, oneHot_mul_spr]
    rfl
  | succ k ih =>
    refine ⟨fun h => absurd h (Fin.succ_ne_zero k), fun _ => ?_⟩
    rw [hidden_succ, Pi.one_apply, Matrix.mul_one, hA]
    have h1 : (small_spr A 0 θ').read k = θ'.read k := rfl
    have h2 : (small_spr A 0 θ').write k = (1 - cut_spr k + 0 * cut_spr k) • θ'.write k := rfl
    rw [h1, h2, zero_mul, add_zero]
    by_cases hk : k = 0
    · subst hk
      rw [cut_zero_spr, sub_zero, one_smul, ih.1 rfl]
      rfl
    · have h3 : cut_spr k = 1 := ite_eq_right hk
      have h4 : k.castSucc ≠ 0 := fun h => hk (Fin.castSucc_eq_zero_iff.1 h)
      rw [h3, sub_self, zero_smul, Matrix.mul_zero, add_zero, ih.2 h4]

/-- The first block as a function of its input, its read and its write. -/
private def blockFn_spr (q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) :
    Matrix T d ℝ :=
  A.f 0 (q.1 * q.2.1) * q.2.2

omit [DecidableEq T] [DecidableEq d] in
private theorem differentiableAt_blockFn_spr (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) :
    DifferentiableAt ℝ (blockFn_spr A) q := by
  have h1 : AnalyticAt ℝ
      (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ => q.1 * q.2.1) q :=
    analyticAt_matMul_spr analyticAt_fst (analyticAt_fst.comp analyticAt_snd)
  have h2 : AnalyticAt ℝ
      (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ => A.f 0 (q.1 * q.2.1)) q :=
    (hf 0 _ (Set.mem_univ _)).comp h1
  exact (analyticAt_matMul_spr h2 (analyticAt_snd.comp analyticAt_snd)).differentiableAt

/-- The direction of `h_1` in the context `c` along the direction `v` of the weights. -/
private noncomputable def hDot_spr (c : T → V) (θ v : Params A V dOut) : Matrix T d ℝ :=
  rowsCLM_spr A c v + fderiv ℝ (blockFn_spr A) (rmsNorm 0 (rowsCLM_spr A c θ), θ.read 0, θ.write 0)
    (fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (rowsCLM_spr A c θ) (rowsCLM_spr A c v),
      v.read 0, v.write 0)

omit [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- The derivative of `h_1` in the weights. -/
private theorem hasFDerivAt_hOneP_spr (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (c : T → V)
    (θ : Params A V dOut) (h0 : ∀ t, rowsCLM_spr A c θ t ≠ 0) :
    ∃ H' : Params A V dOut →L[ℝ] Matrix T d ℝ, HasFDerivAt (hOneP_spr A c) H' θ ∧
      ∀ v, H' v = hDot_spr A c θ v := by
  have h1 : HasFDerivAt (fun θ' : Params A V dOut => rowsCLM_spr A c θ') (rowsCLM_spr A c) θ :=
    (rowsCLM_spr A c).hasFDerivAt
  have hN : HasFDerivAt (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ)
      (fderiv ℝ (rmsNorm 0) (rowsCLM_spr A c θ)) (rowsCLM_spr A c θ) :=
    (analyticAt_rmsNorm_zero _ h0).differentiableAt.hasFDerivAt
  have h2 := hN.comp θ h1
  have h3 := h2.prodMk ((clmRead_spr A (dIn := V) (dOut := dOut) 0).hasFDerivAt.prodMk
    (clmWrite_spr A (dIn := V) (dOut := dOut) 0).hasFDerivAt (x := θ))
  have h4 := (differentiableAt_blockFn_spr A hf
    (rmsNorm 0 (rowsCLM_spr A c θ), θ.read 0, θ.write 0)).hasFDerivAt
  have h5 := h4.comp θ h3
  have h6 := h1.add h5
  exact ⟨_, h6, fun v => rfl⟩

/-- **The limit of the Jacobian on the context `c`,** when the writes of the later blocks tend to
`0`: these blocks read `N_0(h_1)`. -/
private noncomputable def limit_spr (c : T → V) (θ v : Params A V dOut) : Matrix T dOut ℝ :=
  fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ)
      (hDot_spr A c θ v + wideDir A.tail θ.tail v.tail (rmsNorm 0 (hOneP_spr A c θ))) * θ.D
    + rmsNorm 0 (hOneP_spr A c θ) * v.D

/-- The outputs on all contexts are analytic at the weights with the later writes `0`. -/
private theorem analyticAt_contexts_spr (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A V dOut)
    (h : ∀ (c : T → V) k t, hidden A 1 θ (oneHot c) k t ≠ 0) :
    AnalyticAt ℝ (evalContexts A 1) θ :=
  AnalyticAt.pi fun c => analyticAt_eval_spr A hA hf θ (oneHot c) (h c)

/-- **From the limit to the network.** If every direction with the limit `0` at all contexts lies
in `U`, then at some small later writes the network is defined on all contexts, and its Jacobian
has at least the rank `P - dim U`. -/
private theorem net_spr (hA : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ : Params A V dOut) (h0 : ∀ c t, rowsCLM_spr A c θ t ≠ 0)
    (h1 : ∀ c t, hOneP_spr A c θ t ≠ 0) (U : Submodule ℝ (Params A V dOut))
    (hU : ∀ v, (∀ c, limit_spr A c θ v = 0) → v ∈ U) :
    ∃ θ₂ : Params A V dOut, NonzeroOn A (contextBatch T V) θ₂ ∧
      Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 1 θ₂ + Module.finrank ℝ U := by
  have hfd : ∀ ℓ, Differentiable ℝ (A.f ℓ) := fun ℓ z =>
    ((hf ℓ) z (Set.mem_univ z)).differentiableAt
  have hN : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) →
      DifferentiableAt ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) h := fun h hh =>
    (analyticAt_rmsNorm_zero h hh).differentiableAt
  have hfT : ∀ ℓ, Differentiable ℝ (A.tail.f ℓ) := fun ℓ => hfd ℓ.succ
  have hAT : A.tail.χ = rmsNorm 0 := hA
  -- at `τ = 0` no hidden state has a zero row
  have hne : ∀ (c : T → V) k t, hidden A 1 (small_spr A 0 θ) (oneHot c) k t ≠ 0 := by
    intro c k t
    by_cases hk : k = 0
    · rw [(hidden_small_zero_spr A hA c θ k).1 hk]; exact h0 c t
    · rw [(hidden_small_zero_spr A hA c θ k).2 hk]; exact h1 c t
  have hev := analyticAt_contexts_spr A hA hf (small_spr A 0 θ) hne
  let Wl := LinearMap.toContinuousLinearMap (linLW_spr A (V := V) (dOut := dOut))
  have hSe : ∀ (τ : ℝ) (θ' : Params A V dOut),
      small_spr A τ θ' = (θ' - Wl θ') + τ • Wl θ' := fun τ θ' => small_eq_spr A τ θ'
  have hcont : Continuous fun τ : ℝ => small_spr A τ θ := by
    simp only [hSe]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), AnalyticAt ℝ (evalContexts A 1) (small_spr A τ θ) :=
    hcont.continuousAt.eventually hev.eventually_analyticAt
  -- for small `τ` no hidden state has a zero row
  have hdom : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (c : T → V) k t,
      hidden A 1 (small_spr A τ θ) (oneHot c) k t ≠ 0 := by
    refine eventually_all.2 fun c => eventually_all.2 fun k => eventually_all.2 fun t => ?_
    have h2 := analyticAt_hidden_spr A hA hf (small_spr A 0 θ) (oneHot c) (hne c) k
    have h3 : AnalyticAt ℝ (fun θ' : Params A V dOut => hidden A 1 θ' (oneHot c) k t)
        (small_spr A 0 θ) := analyticAt_pi_iff.1 h2 t
    have h4 : ContinuousAt (fun τ : ℝ => hidden A 1 (small_spr A τ θ) (oneHot c) k t) 0 :=
      ContinuousAt.comp (f := fun τ : ℝ => small_spr A τ θ) (x := (0 : ℝ))
        (g := fun θ' : Params A V dOut => hidden A 1 θ' (oneHot c) k t) h3.continuousAt
        hcont.continuousAt
    exact h4.eventually_ne (hne c k t)
  -- `G τ θ'` is the outputs on all contexts at `θ'_τ`
  set G : ℝ → Params A V dOut → ((T → V) → Matrix T dOut ℝ) :=
    fun τ θ' => evalContexts A 1 (small_spr A τ θ') with hGdef
  have hGc : ContDiffAt ℝ 2 (fun p : ℝ × Params A V dOut => G p.1 p.2) ((0 : ℝ), θ) := by
    have hS : ContDiff ℝ 2 (fun p : ℝ × Params A V dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) :=
      (contDiff_snd.sub (Wl.contDiff.comp contDiff_snd)).add
        (contDiff_fst.smul (Wl.contDiff.comp contDiff_snd))
    have hE : ContDiffAt ℝ 2 (evalContexts A 1 (V := V) (dOut := dOut))
        ((θ - Wl θ) + (0 : ℝ) • Wl θ) := by
      have h : ContDiffAt ℝ 2 (evalContexts A 1 (V := V) (dOut := dOut)) (small_spr A 0 θ) :=
        hev.contDiffAt
      rw [hSe] at h
      exact h
    have hc := hE.comp ((0 : ℝ), θ) hS.contDiffAt
    have hfun : (fun p : ℝ × Params A V dOut => G p.1 p.2) = evalContexts A 1
        ∘ (fun p : ℝ × Params A V dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) := by
      funext p
      show evalContexts A 1 (small_spr A p.1 p.2) = evalContexts A 1 _
      rw [hSe]
    rw [hfun]
    exact hc
  obtain ⟨O, hO, hGO⟩ := hGc.contDiffOn (m := 2) le_rfl (by simp)
  -- `G τ θ'` at the context `c`, by the network after the first block
  have hGt : ∀ τ θ' c, G τ θ' c
      = eval A.tail 1 ((tailP_spr A c θ').smallWrites τ) (1 : Matrix T T ℝ) := fun τ θ' c =>
    eval_small_spr A hA c τ θ'
  have hone : ∀ (c : T → V) (θ' : Params A V dOut),
      (1 : Matrix T T ℝ) * (tailP_spr A c θ').E = hOneP_spr A c θ' := fun c θ' =>
    Matrix.one_mul _
  -- `G 0 θ' = N_0(h_1) D'` and its derivative at `θ`
  have hG0 : G 0 = fun θ' c => rmsNorm 0 (hOneP_spr A c θ') * θ'.D := by
    funext θ' c
    rw [hGt, eval_smallWrites_zero_norm, hone, hAT]
    rfl
  choose H' hH' hHv using fun c => hasFDerivAt_hOneP_spr A hf c θ (h0 c)
  have hD : ∀ c, ∃ g' : Params A V dOut →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : Params A V dOut => rmsNorm 0 (hOneP_spr A c θ') * θ'.D) g' θ ∧
        ∀ v, g' v = fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ)
            (hDot_spr A c θ v) * θ.D + rmsNorm 0 (hOneP_spr A c θ) * v.D := by
    intro c
    have hc := (hN _ (h1 c)).hasFDerivAt.comp θ (hH' c)
    have hc' : HasFDerivAt (fun θ' : Params A V dOut => rmsNorm 0 (hOneP_spr A c θ'))
        ((fderiv ℝ (rmsNorm 0) (hOneP_spr A c θ)).comp (H' c)) θ := hc
    obtain ⟨b', hb, hbv⟩ := hasFDerivAt_mul_spr hc' (clmD_spr A (dIn := V)).hasFDerivAt
    refine ⟨b', hb, fun v => ?_⟩
    rw [hbv, ContinuousLinearMap.comp_apply, hHv]
    rfl
  choose a' ha ha' using hD
  have hD0 : ∀ v, fderiv ℝ (G 0) θ v
      = fun c => fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ)
            (hDot_spr A c θ v) * θ.D + rmsNorm 0 (hOneP_spr A c θ) * v.D := by
    intro v
    have hd : HasFDerivAt (G 0) (ContinuousLinearMap.pi a') θ := by
      rw [hG0]
      exact hasFDerivAt_pi.2 ha
    rw [hd.fderiv]
    funext c
    exact ha' c v
  -- `∂_τ G(0, θ')`
  have hG1 : ∀ θ' : Params A V dOut, (∀ c t, hOneP_spr A c θ' t ≠ 0) →
      deriv (fun τ => G τ θ') 0
        = fun c => fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ')
            (∑ ℓ : Fin L, A.f ℓ.succ (rmsNorm 0 (hOneP_spr A c θ') * θ'.read ℓ.succ)
              * θ'.write ℓ.succ) * θ'.D := by
    intro θ' hθ'
    have hd : HasDerivAt (fun τ => G τ θ') (fun c =>
        fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ')
            (∑ ℓ : Fin L, A.f ℓ.succ (rmsNorm 0 (hOneP_spr A c θ') * θ'.read ℓ.succ)
              * θ'.write ℓ.succ) * θ'.D) 0 := by
      refine hasDerivAt_pi.2 fun c => ?_
      simp only [hGt]
      have h2 := hasDerivAt_eval_smallWrites_spr A.tail (tailP_spr A c θ') (1 : Matrix T T ℝ)
        (by rw [hone, hAT]; exact hN _ (hθ' c)) (fun ℓ => (hfT ℓ).continuous)
      rw [hone, hAT] at h2
      exact h2
    exact hd.deriv
  let Pl := LinearMap.toContinuousLinearMap (linPi_spr A (V := V) (dOut := dOut))
  -- along `θ + s π η` the hidden state `h_1` and the readout stay the same
  have hline : ∀ (η : Params A V dOut) (s : ℝ) (c : T → V),
      hOneP_spr A c (θ + s • Pl η) = hOneP_spr A c θ := by
    intro η s c
    have e1 : rowsCLM_spr A c (θ + s • Pl η) = rowsCLM_spr A c θ := by
      rw [map_add, map_smul]
      have : rowsCLM_spr A c (Pl η) = 0 := rfl
      rw [this, smul_zero, add_zero]
    have e2 : (θ + s • Pl η).read 0 = θ.read 0 := by
      show θ.read 0 + s • (cut_spr 0 • η.read 0) = _
      rw [cut_zero_spr, zero_smul, smul_zero, add_zero]
    have e3 : (θ + s • Pl η).write 0 = θ.write 0 := by
      show θ.write 0 + s • (cut_spr 0 • η.write 0) = _
      rw [cut_zero_spr, zero_smul, smul_zero, add_zero]
    simp only [hOneP_spr, e1, e2, e3]
  have hD1 : ∀ η, fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (Pl η)
      = fun c => fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ)
          (wideDir A.tail θ.tail η.tail (rmsNorm 0 (hOneP_spr A c θ))) * θ.D := by
    intro η
    refine fderiv_apply_eq_of_line_spr (differentiableAt_deriv_spr G θ hGc) ?_
    have he : ∀ s : ℝ, deriv (fun τ => G τ (θ + s • Pl η)) 0
        = fun c => fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (hOneP_spr A c θ)
          (∑ ℓ : Fin L, A.tail.f ℓ (rmsNorm 0 (hOneP_spr A c θ)
              * (θ.tail.read ℓ + s • η.tail.read ℓ))
            * (θ.tail.write ℓ + s • η.tail.write ℓ)) * θ.D := by
      intro s
      rw [hG1 _ (fun c t => by rw [hline]; exact h1 c t)]
      funext c
      have e2 : ∀ ℓ : Fin L, (θ + s • Pl η).read ℓ.succ
          = θ.tail.read ℓ + s • η.tail.read ℓ := fun ℓ => by
        show θ.read ℓ.succ + s • (cut_spr ℓ.succ • η.read ℓ.succ) = _
        rw [cut_succ_spr, one_smul]
        rfl
      have e3 : ∀ ℓ : Fin L, (θ + s • Pl η).write ℓ.succ
          = θ.tail.write ℓ + s • η.tail.write ℓ := fun ℓ => by
        show θ.write ℓ.succ + s • (cut_spr ℓ.succ • η.write ℓ.succ) = _
        rw [cut_succ_spr, one_smul]
        rfl
      have e4 : (θ + s • Pl η).D = θ.D := by
        show θ.D + s • (0 : Matrix d dOut ℝ) = θ.D
        rw [smul_zero, add_zero]
      rw [hline, e4]
      simp only [e2, e3]
      rfl
    simp only [he]
    refine hasDerivAt_pi.2 fun c => ?_
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ =>
      hasDerivAt_block_line_spr A.tail hfT (rmsNorm 0 (hOneP_spr A c θ)) ℓ (θ.tail.read ℓ)
        (η.tail.read ℓ) (θ.tail.write ℓ) (η.tail.write ℓ)
    have hc := (fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ)
      (hOneP_spr A c θ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
    have hc2 := (mulRightCLM_spr (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    exact hc2
  -- `h_1` does not move along `π η`
  have hDotP : ∀ (c : T → V) (η : Params A V dOut), hDot_spr A c θ (Pl η) = 0 := by
    intro c η
    have e1 : rowsCLM_spr A c (Pl η) = 0 := rfl
    have e2 : (Pl η).read 0 = 0 := by
      show cut_spr 0 • η.read 0 = _
      rw [cut_zero_spr, zero_smul]
    have e3 : (Pl η).write 0 = 0 := by
      show cut_spr 0 • η.write 0 = _
      rw [cut_zero_spr, zero_smul]
    rw [hDot_spr, e1, e2, e3, map_zero, zero_add]
    exact map_zero _
  have hG0P : ∀ η, fderiv ℝ (G 0) θ (Pl η) = 0 := by
    intro η
    rw [hD0]
    funext c
    have e4 : (Pl η).D = 0 := rfl
    rw [hDotP, e4, map_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rfl
  have hV' : ∀ η, fderiv ℝ (G 0) θ (η - Pl η)
      + fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (Pl η) = 0 → η ∈ U := by
    intro η hη
    rw [map_sub, hG0P, sub_zero, hD0, hD1] at hη
    refine hU η fun c => ?_
    have hi := congrFun hη c
    rw [Pi.add_apply, Pi.zero_apply] at hi
    rw [limit_spr, map_add, Matrix.add_mul, ← hi]
    exact add_right_comm _ _ _
  have key := eventually_finrank_le_of_small_parameter_of_contDiffOn G θ O hO hGO Pl hG0P U hV'
  -- the rank of `D_θ G(τ, θ)` is at most that of the Jacobian at `θ_τ`
  have hrank : ∀ τ, AnalyticAt ℝ (evalContexts A 1) (small_spr A τ θ) →
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (G τ) θ).toLinearMap)
        ≤ funDimOneHot A 1 (small_spr A τ θ) := by
    intro τ han
    let S := LinearMap.toContinuousLinearMap (small_spr A (V := V) (dOut := dOut) τ)
    have hEv : DifferentiableAt ℝ (evalContexts A 1) (S θ) := han.differentiableAt
    have hcomp : HasFDerivAt (G τ) ((fderiv ℝ (evalContexts A 1) (S θ)).comp S) θ := by
      have hc := hEv.hasFDerivAt.comp θ S.hasFDerivAt
      exact hc
    rw [hcomp.fderiv]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  obtain ⟨τ, hτ, han, hd⟩ := (key.and ((hnear.filter_mono nhdsWithin_le_nhds).and
    (hdom.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨small_spr A τ θ, fun i j t => hd _ j t,
    hτ.trans (Nat.add_le_add_right (hrank τ han) _)⟩

end Net

/-! ### The linear system of the words and the contexts -/

section Table

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The hidden state `h_1` of the words `h` with the attention weights `y`. -/
private noncomputable def h1_spr (sees : T → T → Prop) [DecidableRel sees] (e : d ≃ H × dh)
    (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) : Matrix T d ℝ :=
  Matrix.of z.1 + headsOut (blockProj e) (offWeights sees z.2) (rmsNorm 0 (Matrix.of z.1))

/-- The direction of the product `C_i` along the read and the write of the first block. -/
private def cd_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (p : Params A (Fin 0) dOut) (i : H) : Matrix d d ℝ :=
  headPart (Sum.inr ∘ Sum.inr) ((p.read 0).submatrix id hb.er.symm) i * (blockVal e i)ᵀ
    + blockVal e i * headOutPart ((p.write 0).submatrix hb.ew.symm id) i

/-- `1` for the exponent `0`, and `0` for the others. -/
private def c0_spr (a : ℤ) : ℝ := if a = 0 then 1 else 0

/-- The coefficient of `λ^a` of the direction of `h_1`, with the wide block of the later ones. -/
private noncomputable def kA_spr (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (p : Params A (Fin 0) dOut)
    (δ : T → d → ℝ) : Matrix T d ℝ :=
  c0_spr a • (Matrix.of δ + wideDir A.tail θ' p.tail (rmsNorm 0 (h1_spr sees e z)))
    + Dt a (rmsNorm 0 (Matrix.of z.1), z.2)
        (Matrix.of fun s => dn_spr (z.1 s) (δ s), p.read 0, p.write 0)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] [DecidableEq dOut] [Fintype d] in
private theorem tail_add_spr {dIn : Type*} (p q : Params A dIn dOut) :
    (p + q).tail = p.tail + q.tail :=
  Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] [DecidableEq dOut] [Fintype d] in
private theorem tail_smul_spr {dIn : Type*} (c : ℝ) (p : Params A dIn dOut) :
    (c • p).tail = c • p.tail :=
  Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) rfl

section KA

variable (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ))

omit [Fintype dOut] [DecidableEq dOut] [Fintype dh] [DecidableEq dh] in
private theorem kA_add_spr (p q : Params A (Fin 0) dOut) (δ δ' : T → d → ℝ) :
    kA_spr e θ' Dt a z (p + q) (δ + δ') = kA_spr e θ' Dt a z p δ + kA_spr e θ' Dt a z q δ' := by
  have h1 : ((Matrix.of fun s => dn_spr (z.1 s) ((δ + δ') s) : Matrix T d ℝ),
        (p + q).read 0, (p + q).write 0)
      = ((Matrix.of fun s => dn_spr (z.1 s) (δ s) : Matrix T d ℝ), p.read 0, p.write 0)
        + ((Matrix.of fun s => dn_spr (z.1 s) (δ' s) : Matrix T d ℝ), q.read 0, q.write 0) := by
    refine Prod.ext ?_ rfl
    ext s j
    exact congrFun (dn_add_spr (z.1 s) (δ s) (δ' s)) j
  have h2 : (Matrix.of (δ + δ') : Matrix T d ℝ) = Matrix.of δ + Matrix.of δ' := rfl
  simp only [kA_spr, h1, h2, map_add, tail_add_spr, wideDir_add, smul_add]
  abel

omit [Fintype dOut] [DecidableEq dOut] [Fintype dh] [DecidableEq dh] in
private theorem kA_smul_spr (c : ℝ) (p : Params A (Fin 0) dOut) (δ : T → d → ℝ) :
    kA_spr e θ' Dt a z (c • p) (c • δ) = c • kA_spr e θ' Dt a z p δ := by
  have h1 : ((Matrix.of fun s => dn_spr (z.1 s) ((c • δ) s) : Matrix T d ℝ),
        (c • p).read 0, (c • p).write 0)
      = c • ((Matrix.of fun s => dn_spr (z.1 s) (δ s) : Matrix T d ℝ), p.read 0, p.write 0) := by
    refine Prod.ext ?_ rfl
    ext s j
    exact congrFun (dn_smul_spr (z.1 s) c (δ s)) j
  have h2 : (Matrix.of (c • δ) : Matrix T d ℝ) = c • Matrix.of δ := rfl
  simp only [kA_spr, h1, h2, map_smul, tail_smul_spr, wideDir_smul, smul_add]
  rw [smul_comm c, smul_comm c]

end KA

omit [DecidableEq d] [Fintype dOut] [DecidableEq dOut] in
private theorem rowCond_add_spr (D₀ D D' : Matrix d dOut ℝ) (v k k' : d → ℝ) :
    rowCond_spr D₀ (D + D') v (k + k') = rowCond_spr D₀ D v k + rowCond_spr D₀ D' v k' := by
  simp only [rowCond_spr, add_vecMul, vecMul_add, dotProduct_add, smul_add, add_smul]
  abel

omit [DecidableEq d] [Fintype dOut] [DecidableEq dOut] in
private theorem rowCond_smul_spr (D₀ D : Matrix d dOut ℝ) (c : ℝ) (v k : d → ℝ) :
    rowCond_spr D₀ (c • D) v (c • k) = c • rowCond_spr D₀ D v k := by
  simp only [rowCond_spr, smul_vecMul, vecMul_smul, dotProduct_smul, smul_add, smul_sub,
    smul_eq_mul, mul_smul, smul_comm c]

/-- The coefficient of `λ^a` of the conditions of a context, as a linear map. -/
private noncomputable def ctxL_spr (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (ι : d ↪ dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) :
    Params A (Fin 0) dOut × (T → d → ℝ) →ₗ[ℝ] (T → dOut → ℝ) where
  toFun q := fun s => rowCond_spr (sel_spr ι) (c0_spr a • q.1.D) (h1_spr sees e z s)
    (kA_spr e θ' Dt a z q.1 q.2 s)
  map_add' q q' := by
    funext s
    have h1 : c0_spr a • (q + q').1.D = c0_spr a • q.1.D + c0_spr a • q'.1.D := smul_add _ _ _
    have h2 : kA_spr e θ' Dt a z (q + q').1 (q + q').2 s
        = kA_spr e θ' Dt a z q.1 q.2 s + kA_spr e θ' Dt a z q'.1 q'.2 s :=
      congrFun (kA_add_spr e θ' Dt a z q.1 q'.1 q.2 q'.2) s
    rw [h1, h2, rowCond_add_spr]
    rfl
  map_smul' c q := by
    funext s
    have h1 : c0_spr a • (c • q).1.D = c • c0_spr a • q.1.D := smul_comm _ _ _
    have h2 : kA_spr e θ' Dt a z (c • q).1 (c • q).2 s = c • kA_spr e θ' Dt a z q.1 q.2 s :=
      congrFun (kA_smul_spr e θ' Dt a z c q.1 q.2) s
    rw [h1, h2, rowCond_smul_spr]
    rfl

/-- The row that moves the word `u` in the contexts of equal words, without the direction of the
word itself. -/
private noncomputable def xw_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ)
    (p : Params A (Fin 0) dOut) : d → ℝ :=
  rmsRow 0 u ᵥ* ∑ i, cd_spr hb e p i + wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0 u)) t
    + (u + rmsRow 0 u) ᵥ* p.D.submatrix id ι

omit [DecidableEq dOut] [Fintype dOut] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem cd_add_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (p q : Params A (Fin 0) dOut) (i : H) :
    cd_spr hb e (p + q) i = cd_spr hb e p i + cd_spr hb e q i := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) (((p + q).read 0).submatrix id hb.er.symm) i
      = headPart (Sum.inr ∘ Sum.inr) ((p.read 0).submatrix id hb.er.symm) i
        + headPart (Sum.inr ∘ Sum.inr) ((q.read 0).submatrix id hb.er.symm) i := rfl
  have h2 : headOutPart (((p + q).write 0).submatrix hb.ew.symm id) i
      = headOutPart ((p.write 0).submatrix hb.ew.symm id) i
        + headOutPart ((q.write 0).submatrix hb.ew.symm id) i := rfl
  rw [cd_spr, cd_spr, cd_spr, h1, h2, Matrix.add_mul, Matrix.mul_add]
  abel

omit [DecidableEq dOut] [Fintype dOut] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem cd_smul_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (c : ℝ) (p : Params A (Fin 0) dOut) (i : H) :
    cd_spr hb e (c • p) i = c • cd_spr hb e p i := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) (((c • p).read 0).submatrix id hb.er.symm) i
      = c • headPart (Sum.inr ∘ Sum.inr) ((p.read 0).submatrix id hb.er.symm) i := rfl
  have h2 : headOutPart (((c • p).write 0).submatrix hb.ew.symm id) i
      = c • headOutPart ((p.write 0).submatrix hb.ew.symm id) i := rfl
  rw [cd_spr, cd_spr, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_add]

section XW

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ)

omit [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
private theorem xw_add_spr (p q : Params A (Fin 0) dOut) :
    xw_spr hb e θ' ι t u (p + q) = xw_spr hb e θ' ι t u p + xw_spr hb e θ' ι t u q := by
  have h1 : (p + q).D.submatrix id ι = p.D.submatrix id ι + q.D.submatrix id ι := rfl
  have h2 : ∀ M N : Matrix T d ℝ, (M + N) t = M t + N t := fun _ _ => rfl
  simp only [xw_spr, cd_add_spr, Finset.sum_add_distrib, vecMul_add, tail_add_spr, wideDir_add,
    h1, h2]
  abel

omit [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
private theorem xw_smul_spr (c : ℝ) (p : Params A (Fin 0) dOut) :
    xw_spr hb e θ' ι t u (c • p) = c • xw_spr hb e θ' ι t u p := by
  have h1 : (c • p).D.submatrix id ι = c • p.D.submatrix id ι := rfl
  have h2 : ∀ M : Matrix T d ℝ, (c • M) t = c • M t := fun _ => rfl
  simp only [xw_spr, cd_smul_spr, ← Finset.smul_sum, vecMul_smul, tail_smul_spr, wideDir_smul,
    h1, h2, smul_add]

end XW

/-- The condition of one word, as a linear map of the weights. -/
private noncomputable def wordN_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ) :
    Params A (Fin 0) dOut →ₗ[ℝ] (d → ℝ) where
  toFun p := dn_spr u (xw_spr hb e θ' ι t u p)
  map_add' p q := by rw [xw_add_spr, dn_add_spr]
  map_smul' c p := by rw [xw_smul_spr, dn_smul_spr]; rfl

/-- The condition of one word, as a linear map of its own direction. -/
private noncomputable def wordM_spr (u : d → ℝ) : (d → ℝ) →ₗ[ℝ] (d → ℝ) where
  toFun δ := dn_spr u (δ + dn_spr u δ)
  map_add' δ δ' := by
    simp only [dn_add_spr]
    abel
  map_smul' c δ := by
    simp only [dn_add_spr, dn_smul_spr, smul_add]
    rfl

/-- The part of the direction of a word orthogonal to it, from the condition of the word. -/
private noncomputable def nuO_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ)
    (p : Params A (Fin 0) dOut) : d → ℝ :=
  -((ri_spr u)⁻¹ * (1 + ri_spr u)⁻¹) • dn_spr u (xw_spr hb e θ' ι t u p)

omit [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- The condition of a word gives its direction up to a multiple of the word. -/
private theorem word_solve_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) {u : d → ℝ} (hu : u ≠ 0)
    (p : Params A (Fin 0) dOut) (δ : d → ℝ)
    (h : wordN_spr hb e θ' ι t u p + wordM_spr u δ = 0) :
    dn_spr u δ = dn_spr u (nuO_spr hb e θ' ι t u p) ∧
      δ = ((u ⬝ᵥ δ) / (u ⬝ᵥ u)) • u + nuO_spr hb e θ' ι t u p := by
  have hr := ri_pos_spr hu
  have h0 : dn_spr u (xw_spr hb e θ' ι t u p) + dn_spr u (δ + dn_spr u δ) = 0 := h
  have h1 : dn_spr u (dn_spr u δ) = ri_spr u • dn_spr u δ := dn_of_dot_spr _ (dot_dn_spr hu _)
  have h1' : dn_spr u (dn_spr u (xw_spr hb e θ' ι t u p))
      = ri_spr u • dn_spr u (xw_spr hb e θ' ι t u p) := dn_of_dot_spr _ (dot_dn_spr hu _)
  have h2 : (1 + ri_spr u) • dn_spr u δ = -dn_spr u (xw_spr hb e θ' ι t u p) := by
    rw [dn_add_spr, h1] at h0
    rw [add_smul, one_smul]
    exact eq_neg_of_add_eq_zero_right h0
  have h3 : dn_spr u δ = -(1 + ri_spr u)⁻¹ • dn_spr u (xw_spr hb e θ' ι t u p) := by
    have h4 : (1 + ri_spr u) ≠ 0 := by positivity
    rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ h4, one_smul]
  have h5 : nuO_spr hb e θ' ι t u p = (ri_spr u)⁻¹ • dn_spr u δ := by
    rw [nuO_spr, h3, smul_smul]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [h5, dn_smul_spr, h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rw [h5]
    exact decomp_dn_spr hu δ

end Table

/-! ### Analyticity -/

section Analytic

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

/-- A family of linear maps on a finite-dimensional space, applied to an analytic vector. -/
private theorem anApply_spr {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : X → V →ₗ[ℝ] E)
    (hF : ∀ v, AnalyticAt ℝ (fun x => F x v) x₀) {q : X → V} (hq : AnalyticAt ℝ q x₀) :
    AnalyticAt ℝ (fun x => F x (q x)) x₀ := by
  let B := Module.finBasis ℝ V
  have h1 : (fun x => F x (q x)) = fun x => ∑ i, B.coord i (q x) • F x (B i) := by
    funext x
    conv_lhs => rw [← B.sum_repr (q x), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [h1]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (((LinearMap.toContinuousLinearMap (B.coord i)).analyticAt _).comp hq).smul (hF (B i))

/-- A family of continuous linear maps on a finite-dimensional space is analytic if its values at
each vector are. -/
private theorem anClm_spr {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → V →L[ℝ] E}
    (hF : ∀ v, AnalyticAt ℝ (fun x => F x v) x₀) : AnalyticAt ℝ F x₀ := by
  let B := Module.finBasis ℝ V
  let co : ∀ _ : Fin (Module.finrank ℝ V), V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (B.coord i)
  have h1 : F = fun p => ∑ i, ContinuousLinearMap.smulRightL ℝ V E (co i) (F p (B i)) := by
    funext p
    ext ψ
    rw [_root_.sum_apply]
    conv_lhs => rw [← B.sum_repr ψ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ V E (co i)).analyticAt _).comp (hF (B i))

/-- The derivative of an analytic map at an analytic point along an analytic direction. -/
private theorem anFderiv_spr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) {g v : X → E} (hg : AnalyticAt ℝ g x₀)
    (hv : AnalyticAt ℝ v x₀) : AnalyticAt ℝ (fun x => fderiv ℝ f (g x) (v x)) x₀ := by
  have h1 : AnalyticAt ℝ (fun x => fderiv ℝ f (g x)) x₀ :=
    (hf.fderiv _ (Set.mem_univ _)).comp hg
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear
    (fderiv ℝ f (g x₀), v x₀)).comp₂ h1 hv

variable {d : Type*} [Fintype d]

private theorem anDot_spr {f g : X → d → ℝ} (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => f x ⬝ᵥ g x) x₀ :=
  Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.1 hf i).fun_mul (analyticAt_pi_iff.1 hg i)

private theorem anVecMul_spr {m : Type*} [Fintype m] {f : X → d → ℝ} (hf : AnalyticAt ℝ f x₀)
    (M : Matrix d m ℝ) : AnalyticAt ℝ (fun x => f x ᵥ* M) x₀ :=
  analyticAt_pi_iff.2 fun j => anDot_spr hf (analyticAt_const (v := fun i => M i j))

private theorem anRms_spr {f : X → d → ℝ} (hf : AnalyticAt ℝ f x₀) (h0 : f x₀ ≠ 0) :
    AnalyticAt ℝ (fun x => rmsRow 0 (f x)) x₀ :=
  (analyticAt_rmsRow_spr h0).comp hf

private theorem anRi_spr {f : X → d → ℝ} (hf : AnalyticAt ℝ f x₀) (h0 : f x₀ ≠ 0) :
    AnalyticAt ℝ (fun x => ri_spr (f x)) x₀ := by
  -- `N_0(u) ⬝ u = |u|² / ρ`
  have h1 : AnalyticAt ℝ (fun x => (rmsRow 0 (f x) ⬝ᵥ f x) / (f x ⬝ᵥ f x)) x₀ :=
    (anDot_spr (anRms_spr hf h0) hf).fun_div (anDot_spr hf hf) (dot_pos_spr h0).ne'
  refine h1.congr ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
  rw [rmsRow_eq_spr, smul_dotProduct, smul_eq_mul, mul_div_assoc, div_self (dot_pos_spr hx).ne',
    mul_one]

private theorem anDn_spr {f g : X → d → ℝ} (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀)
    (h0 : f x₀ ≠ 0) : AnalyticAt ℝ (fun x => dn_spr (f x) (g x)) x₀ := by
  have h1 := anRi_spr hf h0
  exact (h1.fun_smul hg).fun_sub
    ((((anDot_spr hf hg).fun_div analyticAt_const (by
      exact (card_pos_spr h0).ne')).fun_mul (h1.fun_pow 3)).fun_smul hf)

private theorem anRowCond_spr {dOut : Type*} [Fintype dOut] (D₀ D : Matrix d dOut ℝ)
    {f g : X → d → ℝ} (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => rowCond_spr D₀ D (f x) (g x)) x₀ :=
  ((anDot_spr hf hf).fun_smul ((anVecMul_spr hg D₀).fun_add (anVecMul_spr hf D))).fun_sub
    ((anDot_spr hf hg).fun_smul (anVecMul_spr hf D₀))

private theorem anRmsNorm_spr {T : Type*} [Fintype T] {f : X → Matrix T d ℝ}
    (hf : AnalyticAt ℝ f x₀) (h0 : ∀ t, f x₀ t ≠ 0) :
    AnalyticAt ℝ (fun x => rmsNorm 0 (f x)) x₀ :=
  (analyticAt_rmsNorm_zero _ h0).comp hf

private theorem anWide_spr {T dIn dOut : Type*} [Fintype T] {L : ℕ} [DecidableEq d] [Fintype dIn]
    [Fintype dOut] {A : Arch T d L} (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ ψ : Params A dIn dOut) {n : X → Matrix T d ℝ} (hn : AnalyticAt ℝ n x₀) :
    AnalyticAt ℝ (fun x => wideDir A θ ψ (n x)) x₀ := by
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have h1 : ∀ R : Matrix d (A.r ℓ) ℝ, AnalyticAt ℝ (fun x => n x * R) x₀ := fun R =>
    analyticAt_matMul_spr hn analyticAt_const
  have h2 : AnalyticAt ℝ (fun x => fderiv ℝ (A.f ℓ) (n x * θ.read ℓ) (n x * ψ.read ℓ)) x₀ :=
    anFderiv_spr (hf ℓ) (h1 _) (h1 _)
  have h3 : AnalyticAt ℝ (fun x => A.f ℓ (n x * θ.read ℓ)) x₀ :=
    (hf ℓ _ (Set.mem_univ _)).comp (h1 _)
  exact (analyticAt_matMul_spr h2 analyticAt_const).fun_add
    (analyticAt_matMul_spr h3 analyticAt_const)

end Analytic

/-! ### Elimination of the words -/

section Elim

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The row `|v|² u - (u ⬝ v) v`, orthogonal to `v`. -/
private def wv_spr (u v : d → ℝ) : d → ℝ := (v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v

omit [DecidableEq d] in
private theorem dot_wv_spr (u v : d → ℝ) : v ⬝ᵥ wv_spr u v = 0 := by
  rw [wv_spr, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm v u, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The coefficient of `λ^a` of the row at the token `t`, without the part of the word at `t` along
itself. -/
private noncomputable def bA_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (p : Params A (Fin 0) dOut) : d → ℝ :=
  kA_spr e θ' Dt a z p (fun s => nuO_spr hb e θ' ι t (z.1 s) p) t
    + c0_spr a • (h1_spr sees e z t ᵥ* p.D.submatrix id ι)

/-- The factor of the elimination. -/
private noncomputable def gf_spr (sees : T → T → Prop) [DecidableRel sees] (e : d ≃ H × dh) (t : T)
    (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) : ℝ :=
  z.1 t ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t)

omit [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
private theorem nuO_add_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ)
    (p q : Params A (Fin 0) dOut) :
    nuO_spr hb e θ' ι t u (p + q) = nuO_spr hb e θ' ι t u p + nuO_spr hb e θ' ι t u q := by
  rw [nuO_spr, xw_add_spr, dn_add_spr, smul_add]
  rfl

omit [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
private theorem nuO_smul_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T) (u : d → ℝ) (c : ℝ)
    (p : Params A (Fin 0) dOut) :
    nuO_spr hb e θ' ι t u (c • p) = c • nuO_spr hb e θ' ι t u p := by
  rw [nuO_spr, xw_smul_spr, dn_smul_spr, smul_comm]
  rfl

omit [Fintype dOut] [DecidableEq dOut] in
private theorem bA_add_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (p q : Params A (Fin 0) dOut) :
    bA_spr hb e θ' ι t Dt a z (p + q)
      = bA_spr hb e θ' ι t Dt a z p + bA_spr hb e θ' ι t Dt a z q := by
  have h1 : (fun s => nuO_spr hb e θ' ι t (z.1 s) (p + q))
      = (fun s => nuO_spr hb e θ' ι t (z.1 s) p) + fun s => nuO_spr hb e θ' ι t (z.1 s) q :=
    funext fun s => nuO_add_spr hb e θ' ι t (z.1 s) p q
  have h2 : (p + q).D.submatrix id ι = p.D.submatrix id ι + q.D.submatrix id ι := rfl
  have h3 : ∀ M N : Matrix T d ℝ, (M + N) t = M t + N t := fun _ _ => rfl
  simp only [bA_spr, h1, kA_add_spr, h2, vecMul_add, smul_add, h3]
  abel

omit [Fintype dOut] [DecidableEq dOut] in
private theorem bA_smul_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (c : ℝ) (p : Params A (Fin 0) dOut) :
    bA_spr hb e θ' ι t Dt a z (c • p) = c • bA_spr hb e θ' ι t Dt a z p := by
  have h1 : (fun s => nuO_spr hb e θ' ι t (z.1 s) (c • p))
      = c • fun s => nuO_spr hb e θ' ι t (z.1 s) p :=
    funext fun s => nuO_smul_spr hb e θ' ι t (z.1 s) c p
  have h2 : (c • p).D.submatrix id ι = c • p.D.submatrix id ι := rfl
  have h3 : ∀ M : Matrix T d ℝ, (c • M) t = c • M t := fun _ => rfl
  simp only [bA_spr, h1, kA_smul_spr, h2, vecMul_smul, smul_add, h3]
  rw [smul_comm c]

/-- The coefficient of `λ^a` of the elimination map. -/
private noncomputable def elimE_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) :
    Params A (Fin 0) dOut →ₗ[ℝ] (d → ℝ) where
  toFun p := -(bA_spr hb e θ' ι t Dt a z p ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t)) • z.1 t
    + (c0_spr a * gf_spr sees e t z) • nuO_spr hb e θ' ι t (z.1 t) p
  map_add' p q := by
    rw [bA_add_spr, nuO_add_spr, add_dotProduct, neg_add, add_smul, smul_add]
    abel
  map_smul' c p := by
    rw [bA_smul_spr, nuO_smul_spr, smul_dotProduct, RingHom.id_apply]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

omit [DecidableEq d] [Fintype dOut] [DecidableEq dOut] in
private theorem rowCond_pair_spr (D₀ D : Matrix d dOut ℝ) (lam : ℝ) (v k₀ k₁ : d → ℝ) :
    lam ^ (0 : ℤ) • rowCond_spr D₀ (c0_spr 0 • D) v k₀
        + lam ^ (1 : ℤ) • rowCond_spr D₀ (c0_spr 1 • D) v k₁
      = rowCond_spr D₀ D v (k₀ + lam • k₁) := by
  have h0 : c0_spr 0 = 1 := ite_eq_left rfl
  have h1 : c0_spr 1 = 0 := ite_eq_right one_ne_zero
  rw [zpow_zero, one_smul, zpow_one, h0, h1, ← rowCond_smul_spr, ← rowCond_add_spr, one_smul,
    zero_smul, smul_zero, add_zero]

omit [Fintype dOut] in
/-- **The words are determined.** At every context the condition at the token `t` gives the
direction of its word from the directions of the weights. -/
private theorem elim_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut) (t : T)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (lam : ℝ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (hz : ∀ s, z.1 s ≠ 0)
    (hz1 : h1_spr sees e z t ≠ 0) (p : Params A (Fin 0) dOut) (δ : T → d → ℝ)
    (hw : ∀ s, wordN_spr hb e θ' ι t (z.1 s) p + wordM_spr (z.1 s) (δ s) = 0)
    (hc : lam ^ (0 : ℤ) • ctxL_spr e θ' ι Dt 0 z (p, δ) t
      + lam ^ (1 : ℤ) • ctxL_spr e θ' ι Dt 1 z (p, δ) t = 0) :
    gf_spr sees e t z • δ t = lam ^ (0 : ℤ) • elimE_spr hb e θ' ι t Dt 0 z p
      + lam ^ (1 : ℤ) • elimE_spr hb e θ' ι t Dt 1 z p := by
  have h0 : c0_spr 0 = 1 := ite_eq_left rfl
  have h1 : c0_spr 1 = 0 := ite_eq_right one_ne_zero
  have hs := fun s => word_solve_spr hb e θ' ι t (hz s) p (δ s) (hw s)
  obtain ⟨α, hα⟩ : ∃ α, α = (z.1 t ⬝ᵥ δ t) / (z.1 t ⬝ᵥ z.1 t) := ⟨_, rfl⟩
  have hδ : δ t = α • z.1 t + nuO_spr hb e θ' ι t (z.1 t) p := by rw [hα]; exact (hs t).2
  -- the rows with the full directions of the words
  have hk : ∀ a, kA_spr e θ' Dt a z p δ t
      = kA_spr e θ' Dt a z p (fun s => nuO_spr hb e θ' ι t (z.1 s) p) t
        + c0_spr a • α • z.1 t := by
    intro a
    have e1 : (Matrix.of fun s => dn_spr (z.1 s) (δ s) : Matrix T d ℝ)
        = Matrix.of fun s => dn_spr (z.1 s) (nuO_spr hb e θ' ι t (z.1 s) p) :=
      congrArg Matrix.of (funext fun s => (hs s).1)
    have h3 : ∀ M N : Matrix T d ℝ, (M + N) t = M t + N t := fun _ _ => rfl
    have h4 : ∀ (c : ℝ) (M : Matrix T d ℝ), (c • M) t = c • M t := fun _ _ => rfl
    have h5 : ∀ δ : T → d → ℝ, (Matrix.of δ : Matrix T d ℝ) t = δ t := fun _ => rfl
    simp only [kA_spr, e1, h3, h4, h5, hδ, smul_add]
    abel
  -- the condition at the token `t`
  have hc' : rowCond_spr (sel_spr ι) p.D (h1_spr sees e z t)
      (kA_spr e θ' Dt 0 z p δ t + lam • kA_spr e θ' Dt 1 z p δ t) = 0 := by
    rw [← rowCond_pair_spr]
    exact hc
  obtain ⟨⟨m, hm⟩, -, -⟩ := of_rowCond_spr ι p.D hz1 hc'
  -- the product with a row orthogonal to `h_1`
  have hB : ∀ a, bA_spr hb e θ' ι t Dt a z p
      = kA_spr e θ' Dt a z p (fun s => nuO_spr hb e θ' ι t (z.1 s) p) t
        + c0_spr a • (h1_spr sees e z t ᵥ* p.D.submatrix id ι) := fun _ => rfl
  have h6 : α • z.1 t + (bA_spr hb e θ' ι t Dt 0 z p + lam • bA_spr hb e θ' ι t Dt 1 z p)
      = m • h1_spr sees e z t := by
    rw [← hm, hk, hk, hB, hB, h0, h1]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h7 := congrArg (fun x => x ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t)) h6
  simp only [add_dotProduct, smul_dotProduct, dot_wv_spr, smul_eq_mul, mul_zero] at h7
  have h8 : α * gf_spr sees e t z
      = -(bA_spr hb e θ' ι t Dt 0 z p ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t)
        + lam * (bA_spr hb e θ' ι t Dt 1 z p ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t))) :=
    eq_neg_of_add_eq_zero_left h7
  have hE : ∀ a, elimE_spr hb e θ' ι t Dt a z p
      = -(bA_spr hb e θ' ι t Dt a z p ⬝ᵥ wv_spr (z.1 t) (h1_spr sees e z t)) • z.1 t
        + (c0_spr a * gf_spr sees e t z) • nuO_spr hb e θ' ι t (z.1 t) p := fun _ => rfl
  rw [hE, hE, h0, h1, zpow_zero, zpow_one, hδ]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (z.1 t j) * h8

end Elim

/-! ### The coefficients are analytic where no hidden state has a zero row -/

section Domain

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

omit [DecidableEq d] [DecidableEq H] in
private theorem anRow_spr (s : T) (z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)) :
    AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1 s) z₀ :=
  analyticAt_pi_iff.1 (analyticAt_fst (𝕜 := ℝ) (p := z₀)) s

omit [DecidableEq T] [DecidableEq d] in
private theorem anOf_spr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}
    {f : X → T → d → ℝ} (hf : ∀ s, AnalyticAt ℝ (fun x => f x s) x₀) :
    AnalyticAt ℝ (fun x => (Matrix.of (f x) : Matrix T d ℝ)) x₀ :=
  analyticAt_pi_iff.2 hf

omit [DecidableEq d] [DecidableEq H] in
private theorem anNorm_spr {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)} (h0 : ∀ s, z₀.1 s ≠ 0) :
    AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      (rmsNorm 0 (Matrix.of z.1) : Matrix T d ℝ)) z₀ :=
  anRmsNorm_spr (anOf_spr (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1)
    fun s => anRow_spr s z₀) h0

omit [Fintype dh] [DecidableEq dh] in
/-- `h_1` is analytic in the words and the attention weights. -/
private theorem anH1_spr (e : d ≃ H × dh) {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)}
    (h0 : ∀ s, z₀.1 s ≠ 0) : AnalyticAt ℝ (h1_spr sees e) z₀ := by
  have h1 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      ((rmsNorm 0 (Matrix.of z.1) : Matrix T d ℝ), z.2)) z₀ :=
    (anNorm_spr h0).prod analyticAt_snd
  have h2 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      headsOut (blockProj e) (offWeights sees z.2) (rmsNorm 0 (Matrix.of z.1) : Matrix T d ℝ)) z₀ :=
    (analyticOnNhd_headsOut_offWeights (T := T) (sees := sees) (blockProj e)
      (rmsNorm 0 (Matrix.of z₀.1), z₀.2) (Set.mem_univ _)).comp
      (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        ((rmsNorm 0 (Matrix.of z.1) : Matrix T d ℝ), z.2)) h1
  exact (anOf_spr (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1)
    fun s => anRow_spr s z₀).fun_add h2

variable (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (e : d ≃ H × dh)
  (θ' : Params A.tail (Fin 0) dOut)
  {Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ)}
  (hDt : ∀ a q, AnalyticOnNhd ℝ (fun p => Dt a p q) Set.univ)

omit [DecidableEq dOut] [Fintype dh] [DecidableEq dh] in
include hf hDt in
/-- The rows that move are analytic. -/
private theorem anKA_spr (a : ℤ) {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)}
    (h0 : ∀ s, z₀.1 s ≠ 0) (h1 : ∀ s, h1_spr sees e z₀ s ≠ 0) (p : Params A (Fin 0) dOut)
    {δ : (T → d → ℝ) × (H → OffDiag sees → ℝ) → T → d → ℝ}
    (hδ : ∀ s, AnalyticAt ℝ (fun z => δ z s) z₀) (s : T) :
    AnalyticAt ℝ (fun z => kA_spr e θ' Dt a z p (δ z) s) z₀ := by
  have h2 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      wideDir A.tail θ' p.tail (rmsNorm 0 (h1_spr sees e z))) z₀ :=
    anWide_spr (fun ℓ => hf ℓ.succ) θ' p.tail (anRmsNorm_spr (anH1_spr e h0) h1)
  have h3 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      ((Matrix.of fun s => dn_spr (z.1 s) (δ z s) : Matrix T d ℝ), p.read 0, p.write 0)) z₀ :=
    (anOf_spr (f := fun (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) s => dn_spr (z.1 s) (δ z s))
      fun s => anDn_spr (anRow_spr s z₀) (hδ s) (h0 s)).prod analyticAt_const
  have h4 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      Dt a (rmsNorm 0 (Matrix.of z.1), z.2)
        ((Matrix.of fun s => dn_spr (z.1 s) (δ z s) : Matrix T d ℝ), p.read 0, p.write 0)) z₀ := by
    refine anApply_spr (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      (Dt a (rmsNorm 0 (Matrix.of z.1), z.2)).toLinearMap) (fun q => ?_) h3
    exact (hDt a q (rmsNorm 0 (Matrix.of z₀.1), z₀.2) (Set.mem_univ _)).comp
      (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        ((rmsNorm 0 (Matrix.of z.1) : Matrix T d ℝ), z.2)) ((anNorm_spr h0).prod analyticAt_snd)
  have h5 : AnalyticAt ℝ (fun z => kA_spr e θ' Dt a z p (δ z)) z₀ :=
    ((analyticAt_const (v := c0_spr a)).fun_smul ((anOf_spr hδ).fun_add h2)).fun_add h4
  exact analyticAt_pi_iff.1 h5 s

omit [Fintype dh] [DecidableEq dh] in
include hf hDt in
/-- The conditions of a context are analytic. -/
private theorem anCtx_spr (ι : d ↪ dOut) (a : ℤ) {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)}
    (h0 : ∀ s, z₀.1 s ≠ 0) (h1 : ∀ s, h1_spr sees e z₀ s ≠ 0)
    (q : Params A (Fin 0) dOut × (T → d → ℝ)) :
    AnalyticAt ℝ (fun z => ctxL_spr e θ' ι Dt a z q) z₀ :=
  analyticAt_pi_iff.2 fun s =>
    anRowCond_spr _ _ (analyticAt_pi_iff.1 (anH1_spr e h0) s)
      (anKA_spr hf e θ' hDt a h0 h1 q.1 (δ := fun _ => q.2) (fun _ => analyticAt_const) s)

omit [DecidableEq dOut] [DecidableEq T] in
include hf in
/-- The row of the contexts of equal words is analytic. -/
private theorem anXw_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (ι : d ↪ dOut) (t : T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X} {u : X → d → ℝ}
    (hu : AnalyticAt ℝ u x₀) (h0 : u x₀ ≠ 0) (p : Params A (Fin 0) dOut) :
    AnalyticAt ℝ (fun x => xw_spr hb e θ' ι t (u x) p) x₀ := by
  have h1 := anRms_spr hu h0
  have h2 : AnalyticAt ℝ (fun x => (rowsEq T (rmsRow 0 (u x)) : Matrix T d ℝ)) x₀ :=
    anOf_spr (f := fun x _ => rmsRow 0 (u x)) fun _ => h1
  have h3 : AnalyticAt ℝ
      (fun x => wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0 (u x)))) x₀ :=
    anWide_spr (fun ℓ => hf ℓ.succ) θ' p.tail h2
  exact ((anVecMul_spr h1 _).fun_add (analyticAt_pi_iff.1 h3 t)).fun_add
    (anVecMul_spr (hu.fun_add h1) _)

omit [DecidableEq dOut] [DecidableEq T] in
include hf in
private theorem anNuO_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (ι : d ↪ dOut) (t : T)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X} {u : X → d → ℝ}
    (hu : AnalyticAt ℝ u x₀) (h0 : u x₀ ≠ 0) (p : Params A (Fin 0) dOut) :
    AnalyticAt ℝ (fun x => nuO_spr hb e θ' ι t (u x) p) x₀ := by
  have h1 := anRi_spr hu h0
  have h2 := ri_pos_spr h0
  have h3 : 1 + ri_spr (u x₀) ≠ 0 := by positivity
  exact ((h1.fun_inv h2.ne').fun_mul
    ((analyticAt_const.fun_add h1).fun_inv h3)).fun_neg.fun_smul
      (anDn_spr hu (anXw_spr hf e θ' hb ι t hu h0 p) h0)

omit [Fintype dh] [DecidableEq dh] in
private theorem anGf_spr (t : T) {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)}
    (h0 : ∀ s, z₀.1 s ≠ 0) :
    AnalyticAt ℝ (fun z => wv_spr (z.1 t) (h1_spr sees e z t)) z₀ ∧
      AnalyticAt ℝ (gf_spr sees e t) z₀ := by
  have h1 : AnalyticAt ℝ (fun z => h1_spr sees e z t) z₀ := analyticAt_pi_iff.1 (anH1_spr e h0) t
  have h2 := anRow_spr t z₀
  have h3 : AnalyticAt ℝ (fun z => wv_spr (z.1 t) (h1_spr sees e z t)) z₀ :=
    ((anDot_spr h1 h1).fun_smul h2).fun_sub ((anDot_spr h2 h1).fun_smul h1)
  exact ⟨h3, anDot_spr h2 h3⟩

omit [DecidableEq dOut] in
include hf hDt in
/-- The elimination map is analytic. -/
private theorem anElim_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (ι : d ↪ dOut) (t : T)
    (a : ℤ) {z₀ : (T → d → ℝ) × (H → OffDiag sees → ℝ)}
    (h0 : ∀ s, z₀.1 s ≠ 0) (h1 : ∀ s, h1_spr sees e z₀ s ≠ 0) (p : Params A (Fin 0) dOut) :
    AnalyticAt ℝ (fun z => elimE_spr hb e θ' ι t Dt a z p) z₀ := by
  have hn : ∀ s, AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
      nuO_spr hb e θ' ι t (z.1 s) p) z₀ := fun s =>
    anNuO_spr hf e θ' hb ι t (anRow_spr s z₀) (h0 s) p
  have h2 := anKA_spr hf e θ' hDt a h0 h1 p
    (δ := fun z s => nuO_spr hb e θ' ι t (z.1 s) p) hn t
  have h3 : AnalyticAt ℝ (fun z => h1_spr sees e z t) z₀ := analyticAt_pi_iff.1 (anH1_spr e h0) t
  have h4 : AnalyticAt ℝ (fun z => bA_spr hb e θ' ι t Dt a z p) z₀ :=
    h2.fun_add (analyticAt_const.fun_smul (anVecMul_spr h3 _))
  obtain ⟨h5, h6⟩ := anGf_spr (sees := sees) e t h0
  exact ((anDot_spr h4 h5).fun_neg.fun_smul (anRow_spr t z₀)).fun_add
    ((analyticAt_const.fun_mul h6).fun_smul (hn t))

/-! ### The words near one row -/

/-- The row of `h_1` in the contexts of equal words: `u + N_0(u)`. -/
private theorem h1_const_spr (e : d ≃ H × dh) (u : d → ℝ) (y : H → OffDiag sees → ℝ) :
    h1_spr sees e (fun _ => u, y) = rowsEq T (u + rmsRow 0 u) := by
  have h1 : (rmsNorm 0 (Matrix.of fun _ : T => u) : Matrix T d ℝ) = rowsEq T (rmsRow 0 u) := rfl
  rw [h1_spr, h1, headsOut_rowsEq (sum_blockProj e)]
  rfl

omit [DecidableEq d] in
private theorem phi_eq_spr (u : d → ℝ) : u + rmsRow 0 u = (1 + ri_spr u) • u := by
  rw [rmsRow_eq_spr, add_smul, one_smul]

omit [DecidableEq d] in
private theorem phi_ne_zero_spr {u : d → ℝ} (hu : u ≠ 0) : u + rmsRow 0 u ≠ 0 := by
  have h := ri_pos_spr hu
  rw [phi_eq_spr]
  exact smul_ne_zero (by positivity) hu

/-- **The words.** For words near `e₀` no row of `h_0` or `h_1` vanishes, whatever the attention
weights in the ball of radius `2`. -/
private theorem exists_ball_spr (e : d ≃ H × dh) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ u ∈ Metric.ball e₀ ρ, u ≠ 0) ∧
      ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Metric.ball e₀ ρ) →
        z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s, h1_spr sees e z s ≠ 0 := by
  have hK : IsCompact (Metric.closedBall (0 : H → OffDiag sees → ℝ) 2) := isCompact_closedBall _ _
  have h1 : ∀ᶠ x : T → d → ℝ in 𝓝 (fun _ => e₀), ∀ y ∈ Metric.closedBall
      (0 : H → OffDiag sees → ℝ) 2, ∀ s, h1_spr sees e (x, y) s ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    refine eventually_all.2 fun s => ?_
    have h2 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => h1_spr sees e z s)
        (fun _ => e₀, y) := analyticAt_pi_iff.1 (anH1_spr e fun _ => he₀) s
    have h3 : h1_spr sees e ((fun _ => e₀ : T → d → ℝ), y) s ≠ 0 := by
      rw [h1_const_spr]; exact phi_ne_zero_spr he₀
    exact h2.continuousAt.eventually_ne h3
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min ρ ‖e₀‖, lt_min hρ (norm_pos_iff.2 he₀), fun u hu h0 => ?_, fun z hz hy => ?_⟩
  · have h3 : dist u e₀ < ‖e₀‖ := lt_of_lt_of_le hu (min_le_right _ _)
    rw [h0, dist_zero_left] at h3
    exact lt_irrefl _ h3
  · exact h2 ((dist_pi_lt_iff hρ).2 fun s => lt_of_lt_of_le (hz s) (min_le_left _ _)) _
      (Metric.ball_subset_closedBall hy)

end Domain

/-! ### The factor of the elimination is not zero -/

section Factor

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

omit [DecidableEq d] in
/-- Equality in the inequality of Cauchy and Schwarz. -/
private theorem parallel_of_dot_spr {u v : d → ℝ} (hu : u ≠ 0)
    (h : (v ⬝ᵥ v) * (u ⬝ᵥ u) - (u ⬝ᵥ v) * (u ⬝ᵥ v) = 0) : ∃ a : ℝ, v = a • u := by
  have h1 : ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) ⬝ᵥ ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    linear_combination (u ⬝ᵥ u) * h
  have h2 := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h1)
  have h3 := (dot_pos_spr hu).ne'
  refine ⟨(u ⬝ᵥ v) / (u ⬝ᵥ u), ?_⟩
  rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ h3, one_smul]

/-- For `d ≥ 2` every open set contains a row that is not a multiple of a given row in it. -/
private theorem exists_indep_spr (hd : 2 ≤ Fintype.card d) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    {u : d → ℝ} (hu : u ∈ Ω) : ∃ u' ∈ Ω, ∀ a : ℝ, u' ≠ a • u := by
  -- a row that is not a multiple of `u`
  obtain ⟨x, hx⟩ : ∃ x : d → ℝ, ∀ a : ℝ, x ≠ a • u := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hd
    obtain ⟨a, ha⟩ := hcon (Pi.single i 1)
    obtain ⟨c, hc⟩ := hcon (Pi.single j 1)
    have h1 : (1 : ℝ) = a * u i := by simpa using congrFun ha i
    have h2 : (0 : ℝ) = c * u i := by simpa [Pi.single_apply, hij] using congrFun hc i
    have h3 : (1 : ℝ) = c * u j := by simpa using congrFun hc j
    have h4 : u i ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact one_ne_zero h1
    have h5 : c = 0 := (mul_eq_zero.1 h2.symm).resolve_right h4
    rw [h5, zero_mul] at h3
    exact one_ne_zero h3
  -- `u + ε x` for a small `ε ≠ 0`
  have h1 : Tendsto (fun ε : ℝ => u + ε • x) (𝓝 0) (𝓝 u) := by
    have h : Continuous fun ε : ℝ => u + ε • x := by fun_prop
    simpa using h.tendsto 0
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), u + ε • x ∈ Ω :=
    (h1.eventually (hΩ.mem_nhds hu)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨_, h3, fun a ha => hx (ε⁻¹ * (a - 1)) ?_⟩
  have h5 : ε • x = (a - 1) • u := by
    rw [sub_smul, one_smul, ← ha, add_sub_cancel_left]
  rw [← smul_smul, ← h5, smul_smul, inv_mul_cancel₀ h4, one_smul]

omit [DecidableEq H] in
/-- The attention weights of a pair lie in the ball of radius `2`. -/
private theorem pairWeight_mem_spr (t s : T) {ω : H → ℝ} (hω : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) :
    pairWeight sees t s ω ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff two_pos]
  intro i
  rw [pi_norm_lt_iff two_pos]
  intro p
  rw [Real.norm_eq_abs, pairWeight]
  split_ifs
  · rw [abs_of_nonneg (hω i).1]
    linarith [(hω i).2]
  · rw [abs_zero]
    exact two_pos

/-- **The factor.** In every open set of words there is a context at which the factor of the
elimination is not zero. -/
private theorem exists_factor_spr (hd : 2 ≤ Fintype.card d) (e : d ≃ H × dh) {t s₁ : T}
    (h1 : s₁ ≠ t) (ht1 : sees t s₁) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h0 : ∀ u ∈ Ω, u ≠ 0) :
    ∃ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω) ∧
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 ∧ gf_spr sees e t z ≠ 0 := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨u', hu', hind⟩ := exists_indep_spr hd hΩ hu
  refine ⟨(Function.update (fun _ => u) s₁ u', pairWeight sees t s₁ fun _ => 1), fun s => ?_,
    pairWeight_mem_spr t s₁ fun _ => ⟨zero_le_one, le_rfl⟩, fun hg => ?_⟩
  · by_cases hs : s = s₁
    · subst hs
      show Function.update (fun _ => u) s u' s ∈ Ω
      rwa [Function.update_self]
    · show Function.update (fun _ => u) s₁ u' s ∈ Ω
      rwa [Function.update_of_ne hs]
  -- the row of `h_1` at the token `t` is `u + N_0(u')`
  have e1 : (Function.update (fun _ => u) s₁ u' : T → d → ℝ) t = u :=
    Function.update_of_ne (Ne.symm h1) _ _
  have e2 : (Function.update (fun _ => u) s₁ u' : T → d → ℝ) s₁ = u' := Function.update_self _ _ _
  have hv : h1_spr sees e (Function.update (fun _ => u) s₁ u', pairWeight sees t s₁ fun _ => 1) t
      = u + rmsRow 0 u' := by
    have h2 := (headsOut_pair (sees := sees) (sum_blockProj e) (Ne.symm h1) ht1 (fun _ => 1)
      (rmsNorm 0 (Matrix.of (Function.update (fun _ => u) s₁ u' : T → d → ℝ)))).1
    have h3 : h1_spr sees e (Function.update (fun _ => u) s₁ u', pairWeight sees t s₁ fun _ => 1) t
        = (Function.update (fun _ => u) s₁ u' : T → d → ℝ) t
          + headsOut (blockProj e) (offWeights sees (pairWeight sees t s₁ fun _ => 1))
            (rmsNorm 0 (Matrix.of (Function.update (fun _ => u) s₁ u' : T → d → ℝ))) t := rfl
    have h4 : ∀ s, (rmsNorm 0 (Matrix.of (Function.update (fun _ => u) s₁ u' : T → d → ℝ))
        : Matrix T d ℝ) s = rmsRow 0 ((Function.update (fun _ => u) s₁ u' : T → d → ℝ) s) :=
      fun _ => rfl
    rw [h3, h2, h4, h4, e1, e2]
    simp only [one_smul]
    rw [← Matrix.vecMul_sum, sum_blockProj, vecMul_one, add_sub_cancel]
  -- if the factor is zero, this row is a multiple of `u`, and so is `u'`
  have h2 : gf_spr sees e t (Function.update (fun _ => u) s₁ u', pairWeight sees t s₁ fun _ => 1)
      = u ⬝ᵥ wv_spr u (u + rmsRow 0 u') := by
    rw [gf_spr, hv]
    show (Function.update (fun _ => u) s₁ u' : T → d → ℝ) t
      ⬝ᵥ wv_spr ((Function.update (fun _ => u) s₁ u' : T → d → ℝ) t) _ = _
    rw [e1]
  rw [h2, wv_spr, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hg
  obtain ⟨a, ha⟩ := parallel_of_dot_spr (h0 u hu) hg
  have h3 := (ri_pos_spr (h0 u' hu')).ne'
  refine hind ((ri_spr u')⁻¹ * (a - 1)) ?_
  have h4 : ri_spr u' • u' = (a - 1) • u := by
    rw [sub_smul, one_smul, ← ha, ← rmsRow_eq_spr, add_sub_cancel_left]
  rw [← smul_smul, ← h4, smul_smul, inv_mul_cancel₀ h3, one_smul]

omit [DecidableEq dOut] in
/-- **The directions of the words are analytic** near one word of every open set. -/
private theorem exists_analytic_spr (hd : 2 ≤ Fintype.card d)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (ι : d ↪ dOut)
    {Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ)}
    (hDt : ∀ a q, AnalyticOnNhd ℝ (fun p => Dt a p q) Set.univ) {t s₁ : T}
    (h1 : s₁ ≠ t) (ht1 : sees t s₁) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h0 : ∀ u ∈ Ω, u ≠ 0)
    (hh : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω) →
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s, h1_spr sees e z s ≠ 0)
    (p : Params A (Fin 0) dOut) (δ : (d → ℝ) → d → ℝ)
    (hδ : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω) →
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 →
      gf_spr sees e t z • δ (z.1 t)
        = elimE_spr hb e θ' ι t Dt 0 z p + elimE_spr hb e θ' ι t Dt 1 z p) :
    ∃ u₀ ∈ Ω, AnalyticAt ℝ δ u₀ := by
  obtain ⟨z, hz, hy, hg⟩ := exists_factor_spr (sees := sees) hd e h1 ht1 hΩ hne h0
  refine ⟨z.1 t, hz t, ?_⟩
  -- the context `z` with the word `u` at the token `t`
  let c : (d → ℝ) → (T → d → ℝ) × (H → OffDiag sees → ℝ) := fun u => (Function.update z.1 t u, z.2)
  have hc0 : c (z.1 t) = z := by
    show (Function.update z.1 t (z.1 t), z.2) = z
    rw [Function.update_eq_self]
  have hct : ∀ u, (c u).1 t = u := fun u => Function.update_self _ _ _
  have hcs : ∀ u ∈ Ω, ∀ s, (c u).1 s ∈ Ω := by
    intro u hu s
    by_cases hs : s = t
    · subst hs; rw [hct]; exact hu
    · have h2 : (c u).1 s = z.1 s := Function.update_of_ne hs _ _
      rw [h2]; exact hz s
  have hca : AnalyticAt ℝ c (z.1 t) := by
    refine AnalyticAt.prod (analyticAt_pi_iff.2 fun s => ?_) analyticAt_const
    by_cases hs : s = t
    · subst hs
      have h2 : (fun u : d → ℝ => Function.update z.1 s u s) = fun u => u :=
        funext fun u => Function.update_self _ _ _
      rw [h2]
      exact analyticAt_id
    · have h2 : (fun u : d → ℝ => Function.update z.1 t u s) = fun _ => z.1 s :=
        funext fun u => Function.update_of_ne hs _ _
      rw [h2]
      exact analyticAt_const
  have h0z : ∀ s, z.1 s ≠ 0 := fun s => h0 _ (hz s)
  have hG : AnalyticAt ℝ (fun u => gf_spr sees e t (c u)) (z.1 t) :=
    AnalyticAt.comp_of_eq (g := gf_spr sees e t) (anGf_spr e t h0z).2 hca hc0
  have hE : ∀ a, AnalyticAt ℝ (fun u => elimE_spr hb e θ' ι t Dt a (c u) p) (z.1 t) := fun a =>
    AnalyticAt.comp_of_eq (g := fun z => elimE_spr hb e θ' ι t Dt a z p)
      (anElim_spr hf e θ' hDt hb ι t a h0z (hh z hz hy) p) hca hc0
  have hg' : gf_spr sees e t (c (z.1 t)) ≠ 0 := by rw [hc0]; exact hg
  have h2 := (hG.fun_inv hg').fun_smul ((hE 0).fun_add (hE 1))
  refine h2.congr ?_
  filter_upwards [hG.continuousAt.eventually_ne hg', hΩ.mem_nhds (hz t)] with u h3 h4
  have h5 := hδ (c u) (hcs u h4) hy
  rw [hct] at h5
  rw [← h5, smul_smul, inv_mul_cancel₀ h3, one_smul]

end Factor

/-! ### The contexts of the count -/

section Contexts

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The direction of the score matrix `Γ_i(t, s)` along the read of the first block. -/
private noncomputable def gd_spr (hb : IsAttentionPosBlock A 0 sees H dh K b)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (p : Params A (Fin 0) dOut) (i : H) (t s : T) :
    Matrix d d ℝ :=
  kernelProd K (headPart Sum.inl ((p.read 0).submatrix id hb.er.symm) i) (Km i) t s
    + kernelProd K (lam • Q i)
      (headPart (Sum.inr ∘ Sum.inl) ((p.read 0).submatrix id hb.er.symm) i) t s

omit [Fintype dOut] [DecidableEq dOut] in
private theorem firstDir_eq_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (n x : Matrix T d ℝ) (y : H → OffDiag sees → ℝ)
    (p : Params A (Fin 0) dOut) :
    firstDir hb e Q Km lam (n, y) (x, p.read 0, p.write 0)
      = pairHeadsDot (fun i => kernelProd K (lam • Q i) (Km i)) (blockProj e)
        (gd_spr hb Q Km lam p) (cd_spr hb e p) (offWeights sees y) x n := by
  have h1 : blockProj e = fun i => blockVal e i * (blockVal e i)ᵀ :=
    funext fun i => (blockVal_mul_transpose e i).symm
  rw [h1]
  rfl

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
  (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ)
  {Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ)}
  (hDt : ∀ lam p q, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a p) q = firstDir hb e Q Km lam p q)

/-- The direction of `h_1` with the wide block, at the parameter `λ`. -/
private noncomputable def kk_spr (lam : ℝ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ))
    (p : Params A (Fin 0) dOut) (δ : T → d → ℝ) : Matrix T d ℝ :=
  Matrix.of δ + firstDir hb e Q Km lam (rmsNorm 0 (Matrix.of z.1), z.2)
      (Matrix.of fun s => dn_spr (z.1 s) (δ s), p.read 0, p.write 0)
    + wideDir A.tail θ' p.tail (rmsNorm 0 (h1_spr sees e z))

omit [Fintype dOut] [DecidableEq dOut] in
include hDt in
private theorem kA_sum_spr (lam : ℝ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ))
    (p : Params A (Fin 0) dOut) (δ : T → d → ℝ) :
    kA_spr e θ' Dt 0 z p δ + lam • kA_spr e θ' Dt 1 z p δ
      = kk_spr hb e θ' Q Km lam z p δ := by
  have h0 : c0_spr 0 = 1 := ite_eq_left rfl
  have h1 : c0_spr 1 = 0 := ite_eq_right one_ne_zero
  have h2 : ∀ P q, firstDir hb e Q Km lam P q = Dt 0 P q + lam • Dt 1 P q := by
    intro P q
    rw [← hDt, Finset.sum_pair (zero_ne_one), zpow_zero, zpow_one, one_smul]
    rfl
  rw [kk_spr, h2, kA_spr, kA_spr, h0, h1, one_smul, zero_smul, zero_add]
  abel

omit [Fintype dOut] in
include hDt in
/-- The conditions of a context, summed over the powers of `λ`. -/
private theorem ctx_sum_spr (ι : d ↪ dOut) (lam : ℝ)
    (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (p : Params A (Fin 0) dOut) (δ : T → d → ℝ)
    (s : T) :
    lam ^ (0 : ℤ) • ctxL_spr e θ' ι Dt 0 z (p, δ) s
        + lam ^ (1 : ℤ) • ctxL_spr e θ' ι Dt 1 z (p, δ) s
      = rowCond_spr (sel_spr ι) p.D (h1_spr sees e z s) (kk_spr hb e θ' Q Km lam z p δ s) := by
  rw [← kA_sum_spr hb e θ' Q Km hDt]
  exact rowCond_pair_spr _ _ _ _ _ _

/-- The part of the row of a context that depends on its own word only. -/
private noncomputable def lw_spr (p : Params A (Fin 0) dOut) (u δ : d → ℝ) : d → ℝ :=
  δ + dn_spr u δ + rmsRow 0 u ᵥ* ∑ i, cd_spr hb e p i

omit [Fintype dOut] [DecidableEq dOut] in
/-- The rows of a context of equal words. -/
private theorem kk_const_spr (lam : ℝ) (u : d → ℝ) (y : H → OffDiag sees → ℝ)
    (p : Params A (Fin 0) dOut) (δ : d → ℝ) (s : T) :
    kk_spr hb e θ' Q Km lam (fun _ => u, y) p (fun _ => δ) s
      = lw_spr hb e p u δ
        + wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0 (u + rmsRow 0 u))) s := by
  have h1 : (rmsNorm 0 (Matrix.of fun _ : T => u) : Matrix T d ℝ) = rowsEq T (rmsRow 0 u) := rfl
  have h2 : (Matrix.of fun _ : T => dn_spr u δ : Matrix T d ℝ) = rowsEq T (dn_spr u δ) := rfl
  have h3 : (rmsNorm 0 (rowsEq T (u + rmsRow 0 u)) : Matrix T d ℝ)
      = rowsEq T (rmsRow 0 (u + rmsRow 0 u)) := rfl
  have h4 := firstDir_eq_spr hb e Q Km lam (rmsNorm 0 (Matrix.of fun _ : T => u))
    (Matrix.of fun _ : T => dn_spr u δ) y p
  rw [h1, h2, pairHeadsDot_rowsEq (sum_blockProj e)] at h4
  have h5 : ∀ M N : Matrix T d ℝ, (M + N) s = M s + N s := fun _ _ => rfl
  rw [kk_spr, h1_const_spr, h3]
  simp only [h1, h2, h4, h5]
  show δ + (dn_spr u δ + rmsRow 0 u ᵥ* ∑ i, cd_spr hb e p i) + _ = _
  simp only [lw_spr, add_assoc]

omit [Fintype dOut] [DecidableEq dOut] in
/-- The rows of a context in which the token `t` attends to itself and to `s`. -/
private theorem kk_pair_spr (lam : ℝ) (h : T → d → ℝ) {t s : T} (hts : t ≠ s) (hs : sees t s)
    (ω : H → ℝ) (p : Params A (Fin 0) dOut) (δ : T → d → ℝ) :
    (kk_spr hb e θ' Q Km lam (h, pairWeight sees t s ω) p δ t
      = lw_spr hb e p (h t) (δ t)
        + headsChange (blockProj e) (cd_spr hb e p) (fun i => kernelProd K (lam • Q i) (Km i) t s)
          (fun i => gd_spr hb Q Km lam p i t s) (fun i => kernelProd K (lam • Q i) (Km i) t t)
          (fun i => gd_spr hb Q Km lam p i t t) ω (rmsRow 0 (h t)) (rmsRow 0 (h s))
          (dn_spr (h t) (δ t)) (dn_spr (h s) (δ s))
        + wideDir A.tail θ' p.tail
          (rmsNorm 0 (h1_spr sees e (h, pairWeight sees t s ω))) t) ∧
    ∀ t', t' ≠ t → kk_spr hb e θ' Q Km lam (h, pairWeight sees t s ω) p δ t'
      = lw_spr hb e p (h t') (δ t') + wideDir A.tail θ' p.tail
          (rmsNorm 0 (h1_spr sees e (h, pairWeight sees t s ω))) t' := by
  have h4 := firstDir_eq_spr hb e Q Km lam (rmsNorm 0 (Matrix.of h))
    (Matrix.of fun s => dn_spr (h s) (δ s)) (pairWeight sees t s ω) p
  obtain ⟨h6, h7⟩ := pairHeadsDot_pair (sees := sees) (sum_blockProj e)
    (fun i => kernelProd K (lam • Q i) (Km i)) (gd_spr hb Q Km lam p) (cd_spr hb e p) hts hs ω
    (Matrix.of fun s => dn_spr (h s) (δ s)) (rmsNorm 0 (Matrix.of h))
  rw [← h4] at h6 h7
  have h5 : ∀ (M N : Matrix T d ℝ) s, (M + N) s = M s + N s := fun _ _ _ => rfl
  refine ⟨?_, fun t' ht' => ?_⟩
  · rw [kk_spr, h5, h5, h6, lw_spr]
    show δ t + (dn_spr (h t) (δ t) + rmsRow 0 (h t) ᵥ* ∑ i, cd_spr hb e p i + _) + _ = _
    simp only [add_assoc]
    rfl
  · rw [kk_spr, h5, h5, h7 t' ht', lw_spr]
    show δ t' + (dn_spr (h t') (δ t') + rmsRow 0 (h t') ᵥ* ∑ i, cd_spr hb e p i) + _ = _
    simp only [add_assoc]

/-- The rows of `h_1` in such a context. -/
private theorem h1_pair_spr (h : T → d → ℝ) {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ) :
    h1_spr sees e (h, pairWeight sees t s ω) t = h t + rmsRow 0 (h t)
        + ∑ i, ω i • ((rmsRow 0 (h s) - rmsRow 0 (h t)) ᵥ* blockProj e i) ∧
      ∀ t', t' ≠ t → h1_spr sees e (h, pairWeight sees t s ω) t' = h t' + rmsRow 0 (h t') := by
  obtain ⟨h6, h7⟩ := headsOut_pair (sees := sees) (sum_blockProj e) hts hs ω
    (rmsNorm 0 (Matrix.of h))
  have h3 : ∀ t', h1_spr sees e (h, pairWeight sees t s ω) t'
      = h t' + headsOut (blockProj e) (offWeights sees (pairWeight sees t s ω))
        (rmsNorm 0 (Matrix.of h)) t' := fun _ => rfl
  refine ⟨?_, fun t' ht' => ?_⟩
  · rw [h3, h6, ← add_assoc]
    rfl
  · rw [h3, h7 t' ht']
    rfl

omit [DecidableEq d] [DecidableEq H] in
private theorem headsChange_zero_spr (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) (n n' x x' : d → ℝ) :
    headsChange P Cd Γ Γd Γ0 Γd0 (fun _ => 0) n n' x x' = 0 := by
  simp only [headsChange, zero_smul, zero_mul, add_zero, Finset.sum_const_zero]

end Contexts

/-! ### The count: what the conditions on all contexts leave -/

section Count

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- A linear form that vanishes on an open set is zero. -/
private theorem lin_zero_spr {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) {u : d → ℝ}
    (hu : u ∈ Ω) (w : d → ℝ) (h : ∀ x ∈ Ω, x ⬝ᵥ w = 0) : w = 0 := by
  funext i
  have h1 : Tendsto (fun ε : ℝ => u + ε • (Pi.single i 1 : d → ℝ)) (𝓝 0) (𝓝 u) := by
    have h : Continuous fun ε : ℝ => u + ε • (Pi.single i 1 : d → ℝ) := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨ε, h3, h4⟩ := (((h1.eventually (hΩ.mem_nhds hu)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h5 := h _ h3
  rw [add_dotProduct, h u hu, zero_add, smul_dotProduct, single_dotProduct, one_mul,
    smul_eq_mul] at h5
  exact (mul_eq_zero.1 h5).resolve_left h4

/-- A quadratic form that vanishes on an open set has an antisymmetric matrix. -/
private theorem quad_zero_spr {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) {u : d → ℝ}
    (hu : u ∈ Ω) (Y : Matrix d d ℝ) (h : ∀ x ∈ Ω, (x ᵥ* Y) ⬝ᵥ x = 0) : Yᵀ = -Y := by
  -- the form vanishes everywhere
  have hq : ∀ x : d → ℝ, (x ᵥ* Y) ⬝ᵥ x = 0 := by
    intro x
    have h1 : Tendsto (fun ε : ℝ => u + ε • x) (𝓝 0) (𝓝 u) := by
      have h : Continuous fun ε : ℝ => u + ε • x := by fun_prop
      simpa using h.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => u + (-ε) • x) (𝓝 0) (𝓝 u) := by
      have h : Continuous fun ε : ℝ => u + (-ε) • x := by fun_prop
      simpa using h.tendsto 0
    obtain ⟨ε, ⟨h3, h3'⟩, h4⟩ := ((((h1.eventually (hΩ.mem_nhds hu)).and
      (h2.eventually (hΩ.mem_nhds hu))).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have e0 := h u hu
    have e1 := h _ h3
    have e2 := h _ h3'
    simp only [add_vecMul, smul_vecMul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at e1 e2
    have e3 : (2 * ε ^ 2) * ((x ᵥ* Y) ⬝ᵥ x) = 0 := by linear_combination e1 + e2 - 2 * e0
    have e4 : ε ≠ 0 := h4
    exact (mul_eq_zero.1 e3).resolve_left (by positivity)
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  have hi := hq (Pi.single i 1)
  have hj := hq (Pi.single j 1)
  have hij := hq (Pi.single i 1 + Pi.single j 1)
  simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, Pi.add_apply,
    Matrix.row_apply, mul_one] at hi hj hij
  linarith

omit [DecidableEq d] in
/-- `u ↦ u + N_0(u)` has the inverse `v ↦ v - N_0(v)` near the images of the words. -/
private theorem phi_inv_spr {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) {u : d → ℝ} (hu : u ∈ Ω)
    (h0 : u ≠ 0) :
    ∀ᶠ v in 𝓝 (u + rmsRow 0 u), v - rmsRow 0 v ∈ Ω ∧
      (v - rmsRow 0 v) + rmsRow 0 (v - rmsRow 0 v) = v := by
  have hr := ri_pos_spr h0
  have hv : u + rmsRow 0 u ≠ 0 := phi_ne_zero_spr h0
  have e1 : rmsRow 0 (u + rmsRow 0 u) = rmsRow 0 u := by
    rw [phi_eq_spr, rmsRow_smul_spr (by positivity)]
  have h1 : ContinuousAt (fun v : d → ℝ => v - rmsRow 0 v) (u + rmsRow 0 u) :=
    continuousAt_id.sub (analyticAt_rmsRow_spr hv).continuousAt
  have h2 : ∀ᶠ v in 𝓝 (u + rmsRow 0 u), v - rmsRow 0 v ∈ Ω :=
    h1.eventually (hΩ.mem_nhds (by
      show u + rmsRow 0 u - rmsRow 0 (u + rmsRow 0 u) ∈ Ω
      rwa [e1, add_sub_cancel_right]))
  -- `1 / ρ < 1` at the image of a word
  have h3 : ri_spr (u + rmsRow 0 u) < 1 := by
    have h4 : ri_spr (u + rmsRow 0 u) • (u + rmsRow 0 u) = ri_spr u • u := by
      rw [← rmsRow_eq_spr, e1, rmsRow_eq_spr]
    have h5 : (ri_spr (u + rmsRow 0 u) * (1 + ri_spr u) - ri_spr u) • u = 0 := by
      rw [sub_smul, mul_smul, ← phi_eq_spr, h4, sub_self]
    have h6 := sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0)
    by_contra h7
    push Not at h7
    nlinarith
  have h4 : ∀ᶠ v in 𝓝 (u + rmsRow 0 u), ri_spr v < 1 :=
    (anRi_spr analyticAt_id hv).continuousAt.eventually_lt continuousAt_const h3
  filter_upwards [h2, h4] with v h5 h6
  refine ⟨h5, ?_⟩
  have h7 : v - rmsRow 0 v = (1 - ri_spr v) • v := by
    rw [rmsRow_eq_spr, sub_smul, one_smul]
  have h8 : rmsRow 0 (v - rmsRow 0 v) = rmsRow 0 v := by
    rw [h7, rmsRow_smul_spr (by linarith)]
  rw [h8, sub_add_cancel]

omit [DecidableEq T] in
/-- **From an open set of hidden states to the whole sphere.** If every row of the wide block at
`N_0(h)` moves by a multiple of the row of `h`, for the `h` with rows near `v₀`, the direction lies
in `sphereDirs`. -/
private theorem mem_sphereDirs_spr {L : ℕ} {A : Arch T d L} {dOut : Type*} [Fintype dOut]
    (hd : 2 ≤ Fintype.card d) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ ψ : Params A (Fin 0) dOut) {v₀ : d → ℝ} (hv₀ : v₀ ≠ 0)
    (h : ∀ᶠ x : Matrix T d ℝ in 𝓝 (rowsEq T v₀), ∀ s, ∃ a : ℝ,
      wideDir A θ ψ (rmsNorm 0 x) s = a • x s) :
    (⟨0, ψ.read, ψ.write, 0⟩ : Params A (Fin 0) dOut) ∈ sphereDirs A θ := by
  refine ⟨rfl, rfl, fun n hn s => ?_⟩
  have hw : wideDir A θ (⟨0, ψ.read, ψ.write, 0⟩ : Params A (Fin 0) dOut) n = wideDir A θ ψ n := rfl
  rw [hw]
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn0 : ∀ s, n s ≠ 0 := fun s h0 => by
    have h1 := hn s
    rw [h0, zero_dotProduct] at h1
    exact hcard h1.symm
  have hN : (rmsNorm 0 n : Matrix T d ℝ) = n := by
    ext s i
    show rmsRow 0 (n s) i = n s i
    simp only [rmsRow, hn s, div_self hcard, add_zero, Real.sqrt_one, inv_one, one_smul]
  -- the hidden states without a zero row are connected
  have hc : IsPreconnected {x : Matrix T d ℝ | ∀ s, x s ≠ 0} := by
    have h1 : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [rank_fun']
      exact_mod_cast hd
    have h2 := isPreconnected_univ_pi (fun _ : T => h1)
    have h3 : {x : Matrix T d ℝ | ∀ s, x s ≠ 0}
        = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) := by
      refine Set.ext fun x => ?_
      exact ⟨fun h t _ => h t, fun h t => h t (Set.mem_univ t)⟩
    rw [h3]
    exact h2
  -- the minors of the row and its direction
  have key : ∀ i j, wideDir A θ ψ n s i * n s j - wideDir A θ ψ n s j * n s i = 0 := by
    intro i j
    have h1 : AnalyticOnNhd ℝ (fun x : Matrix T d ℝ =>
        wideDir A θ ψ (rmsNorm 0 x) s i * x s j - wideDir A θ ψ (rmsNorm 0 x) s j * x s i)
        {x : Matrix T d ℝ | ∀ s, x s ≠ 0} := by
      intro x hx
      have h2 : AnalyticAt ℝ (fun x : Matrix T d ℝ => wideDir A θ ψ (rmsNorm 0 x)) x :=
        anWide_spr hf θ ψ (anRmsNorm_spr analyticAt_id hx)
      have h3 : ∀ i, AnalyticAt ℝ (fun x : Matrix T d ℝ => wideDir A θ ψ (rmsNorm 0 x) s i) x :=
        fun i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h2 s) i
      have h4 : ∀ i, AnalyticAt ℝ (fun x : Matrix T d ℝ => x s i) x := fun i =>
        analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℝ) (z := x)) s) i
      exact ((h3 i).fun_mul (h4 j)).fun_sub ((h3 j).fun_mul (h4 i))
    have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc
      (show rowsEq T v₀ ∈ {x : Matrix T d ℝ | ∀ s, x s ≠ 0} from fun _ => hv₀) (by
        filter_upwards [h] with x hx
        obtain ⟨a, ha⟩ := hx s
        rw [ha]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        ring)
      (show n ∈ {x : Matrix T d ℝ | ∀ s, x s ≠ 0} from hn0)
    simp only [hN, Pi.zero_apply] at h2
    exact h2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hn0 s)
  have hi' : n s i ≠ 0 := hi
  refine ⟨wideDir A θ ψ n s i / n s i, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi']
  linear_combination -(key i k)

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
  (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ)

/-- **What the conditions on all contexts leave.** -/
private theorem count_spr (hd : 2 ≤ Fintype.card d) [Nonempty dh]
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (ι : d ↪ dOut) {t s₁ : T} (hs₁ : s₁ ≠ t)
    (ht₁ : sees t s₁) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (h0 : ∀ u ∈ Ω, u ≠ 0)
    (hh : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω) →
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s, h1_spr sees e z s ≠ 0)
    (p : Params A (Fin 0) dOut) (δ : (d → ℝ) → d → ℝ) {u₀ : d → ℝ} (hu₀ : u₀ ∈ Ω)
    (hδ : AnalyticAt ℝ δ u₀)
    (hctx : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω) →
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s,
      rowCond_spr (sel_spr ι) p.D (h1_spr sees e z s)
        (kk_spr hb e θ' Q Km 1 z p (fun s => δ (z.1 s)) s) = 0) :
    p.D.submatrix id ι ∈ antisymmetric d ∧ p.D = p.D.submatrix id ι * sel_spr ι ∧
      (∃ μ : ℝ, ∀ i, cd_spr hb e p i
        = blockProj e i * (μ • (1 : Matrix d d ℝ) - p.D.submatrix id ι)
          + p.D.submatrix id ι * blockProj e i) ∧
      (∀ s, s ≠ t → sees t s → ∀ i, gd_spr hb Q Km 1 p i t s
        = p.D.submatrix id ι * kernelProd K ((1 : ℝ) • Q i) (Km i) t s
          + kernelProd K ((1 : ℝ) • Q i) (Km i) t s * (p.D.submatrix id ι)ᵀ) ∧
      (⟨0, p.tail.read, p.tail.write, 0⟩ : Params A.tail (Fin 0) dOut) ∈ sphereDirs A.tail θ' := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = p.D.submatrix id ι := ⟨_, rfl⟩
  rw [← hY]
  have hall := fun z hz hy s => of_rowCond_spr ι p.D (hh z hz hy s) (hctx z hz hy s)
  rw [← hY] at hall
  have hball0 : (0 : H → OffDiag sees → ℝ) ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 :=
    Metric.mem_ball_self two_pos
  -- the contexts of equal words
  have hconst : ∀ u ∈ Ω, ∀ s,
      (∃ a : ℝ, lw_spr hb e p u (δ u) + wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0
          (u + rmsRow 0 u))) s + (u + rmsRow 0 u) ᵥ* Y = a • (u + rmsRow 0 u)) ∧
        ((u + rmsRow 0 u) ᵥ* Y) ⬝ᵥ (u + rmsRow 0 u) = 0 ∧
        ∀ b, (∀ j, b ≠ ι j) → ((u + rmsRow 0 u) ᵥ* p.D) b = 0 := by
    intro u hu s
    have h1 := hall (fun _ => u, 0) (fun _ => hu) hball0 s
    have h2 : h1_spr sees e ((fun _ => u : T → d → ℝ), (0 : H → OffDiag sees → ℝ)) s
        = u + rmsRow 0 u := by rw [h1_const_spr]; rfl
    have h3 : kk_spr hb e θ' Q Km 1 ((fun _ => u : T → d → ℝ), (0 : H → OffDiag sees → ℝ)) p
        (fun _ => δ u) s = _ := kk_const_spr hb e θ' Q Km 1 u 0 p (δ u) s
    rw [h2] at h1
    change (∃ a : ℝ, kk_spr hb e θ' Q Km 1 ((fun _ => u : T → d → ℝ),
      (0 : H → OffDiag sees → ℝ)) p (fun _ => δ u) s + _ = _) ∧ _ at h1
    rw [h3] at h1
    exact h1
  -- the direction of the readout
  have hYa : Yᵀ = -Y := by
    refine quad_zero_spr hΩ hu₀ Y fun x hx => ?_
    have h1 := (hconst x hx t).2.1
    have h2 := ri_pos_spr (h0 x hx)
    rw [phi_eq_spr, smul_vecMul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  have hD : p.D = Y * sel_spr ι := by
    ext i b
    by_cases hb' : ∃ j, b = ι j
    · obtain ⟨j, rfl⟩ := hb'
      have h1 : (Y * sel_spr ι) i (ι j) = Y i j := vecMul_sel_spr ι (Y i) j
      rw [h1, hY]
      rfl
    · push Not at hb'
      have h1 : (Y * sel_spr ι) i b = 0 := vecMul_sel_ne_spr ι (Y i) hb'
      rw [h1]
      refine congrFun (lin_zero_spr hΩ hu₀ (fun i => p.D i b) fun x hx => ?_) i
      have h2 := (hconst x hx t).2.2 b hb'
      have h3 := ri_pos_spr (h0 x hx)
      rw [phi_eq_spr, smul_vecMul, Pi.smul_apply, smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  refine ⟨hYa, hD, ?_⟩
  -- the wide block at a hidden state with equal rows, as a function of the row
  obtain ⟨f, hfdef⟩ : ∃ f : T → (d → ℝ) → d → ℝ, f = fun s v =>
    wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0 v)) s := ⟨_, rfl⟩
  have hfs : ∀ s v, f s v = wideDir A.tail θ' p.tail (rowsEq T (rmsRow 0 v)) s := fun s v => by
    rw [hfdef]
  -- when all tokens attend to themselves only, a row depends on its own word
  have hzero : ∀ h : T → d → ℝ, (∀ s, h s ∈ Ω) → ∀ s, ∃ a : ℝ,
      lw_spr hb e p (h s) (δ (h s)) + wideDir A.tail θ' p.tail
          (rmsNorm 0 (Matrix.of fun s => h s + rmsRow 0 (h s))) s + (h s + rmsRow 0 (h s)) ᵥ* Y
        = a • (h s + rmsRow 0 (h s)) := by
    intro h hhΩ s
    have hmem := pairWeight_mem_spr (sees := sees) t s₁ (ω := fun _ : H => (0 : ℝ))
      fun _ => ⟨le_rfl, zero_le_one⟩
    obtain ⟨h1, -⟩ := hall (h, pairWeight sees t s₁ fun _ => 0) hhΩ hmem s
    obtain ⟨h2, h3⟩ := h1_pair_spr (sees := sees) e h (Ne.symm hs₁) ht₁ (fun _ : H => (0 : ℝ))
    have h4 : h1_spr sees e (h, pairWeight sees t s₁ fun _ => 0)
        = Matrix.of fun s => h s + rmsRow 0 (h s) := by
      funext s'
      by_cases hs' : s' = t
      · subst hs'
        rw [h2]
        simp only [zero_smul, Finset.sum_const_zero, add_zero]
        rfl
      · rw [h3 s' hs']
        rfl
    obtain ⟨h5, h6⟩ := kk_pair_spr hb e θ' Q Km 1 h (Ne.symm hs₁) ht₁ (fun _ => (0 : ℝ)) p
      (fun s => δ (h s))
    have h7 : kk_spr hb e θ' Q Km 1 (h, pairWeight sees t s₁ fun _ => 0) p (fun s => δ (h s)) s
        = lw_spr hb e p (h s) (δ (h s)) + wideDir A.tail θ' p.tail
          (rmsNorm 0 (Matrix.of fun s => h s + rmsRow 0 (h s))) s := by
      by_cases hs' : s = t
      · subst hs'
        rw [h5, headsChange_zero_spr, add_zero, h4]
      · rw [h6 s hs', h4]
    have h8 : h1_spr sees e (h, pairWeight sees t s₁ fun _ => 0) s = h s + rmsRow 0 (h s) := by
      rw [h4]; rfl
    rw [h8] at h1
    change ∃ a : ℝ, kk_spr hb e θ' Q Km 1 (h, pairWeight sees t s₁ fun _ => 0) p
      (fun s => δ (h s)) s + _ = _ at h1
    rw [h7] at h1
    exact h1
  -- the rows that are images of words
  have hphi : ∀ u ∈ Ω, (u + rmsRow 0 u) - rmsRow 0 (u + rmsRow 0 u) = u := by
    intro u hu
    have hr := ri_pos_spr (h0 u hu)
    have e1 : rmsRow 0 (u + rmsRow 0 u) = rmsRow 0 u := by
      rw [phi_eq_spr, rmsRow_smul_spr (by positivity)]
    rw [e1, add_sub_cancel_right]
  have hP := phi_inv_spr hΩ hu₀ (h0 u₀ hu₀)
  have hPw : ∀ u ∈ Ω, (u + rmsRow 0 u) - rmsRow 0 (u + rmsRow 0 u) ∈ Ω ∧
      ((u + rmsRow 0 u) - rmsRow 0 (u + rmsRow 0 u))
        + rmsRow 0 ((u + rmsRow 0 u) - rmsRow 0 (u + rmsRow 0 u)) = u + rmsRow 0 u := by
    intro u hu
    rw [hphi u hu]
    exact ⟨hu, rfl⟩
  -- so the wide block at the token `s` depends only on the row of `s`, modulo this row
  have hfst : ∀ v : d → ℝ, (v - rmsRow 0 v ∈ Ω ∧
      (v - rmsRow 0 v) + rmsRow 0 (v - rmsRow 0 v) = v) → ∀ s, ∃ a : ℝ,
      lw_spr hb e p (v - rmsRow 0 v) (δ (v - rmsRow 0 v)) + f s v + v ᵥ* Y = a • v := by
    intro v hv s
    have h1 := (hconst _ hv.1 s).1
    rw [hv.2, ← hfs] at h1
    exact h1
  have hwide : ∀ x : Matrix T d ℝ, (∀ s, x s - rmsRow 0 (x s) ∈ Ω ∧
      (x s - rmsRow 0 (x s)) + rmsRow 0 (x s - rmsRow 0 (x s)) = x s) → ∀ s, ∃ a : ℝ,
      wideDir A.tail θ' p.tail (rmsNorm 0 x) s = f s (x s) + a • x s := by
    intro x hx s
    obtain ⟨a, ha⟩ := hzero (fun s => x s - rmsRow 0 (x s)) (fun s => (hx s).1) s
    obtain ⟨a', ha'⟩ := hfst (x s) (hx s) s
    have h1 : (Matrix.of fun s => (x s - rmsRow 0 (x s)) + rmsRow 0 (x s - rmsRow 0 (x s))
        : Matrix T d ℝ) = x := funext fun s => (hx s).2
    rw [h1, (hx s).2] at ha
    refine ⟨a - a', ?_⟩
    rw [sub_smul, ← ha, ← ha']
    abel
  -- the function of one row is analytic and homogeneous of degree zero
  have hv₀ : u₀ + rmsRow 0 u₀ ≠ 0 := phi_ne_zero_spr (h0 u₀ hu₀)
  have hfa : AnalyticAt ℝ (f t) (u₀ + rmsRow 0 u₀) := by
    have h1 : AnalyticAt ℝ (fun v : d → ℝ => (rowsEq T (rmsRow 0 v) : Matrix T d ℝ))
        (u₀ + rmsRow 0 u₀) :=
      anOf_spr (f := fun v _ => rmsRow 0 v) fun _ => analyticAt_rmsRow_spr hv₀
    have h2 := analyticAt_pi_iff.1 (anWide_spr (fun ℓ => hf ℓ.succ) θ' p.tail h1) t
    rw [hfdef]
    exact h2
  have hhom : ∀ᶠ v in 𝓝 (u₀ + rmsRow 0 u₀), ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ,
      f t (c • v) = f t v + a • v := by
    refine Eventually.of_forall fun v => ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with c hc
    refine ⟨0, ?_⟩
    rw [hfs, hfs, rmsRow_smul_spr hc, zero_smul, add_zero]
  -- near `u₀` the rows of all contexts of two words are images of words
  have hunif : ∀ᶠ q : (d → ℝ) × (d → ℝ) in 𝓝 (u₀, u₀),
      ∀ ω ∈ Set.pi Set.univ fun _ : H => Set.Icc (0 : ℝ) 1,
      (q.1 + rmsRow 0 q.1 + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i))
          - rmsRow 0 (q.1 + rmsRow 0 q.1
            + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i)) ∈ Ω ∧
        ((q.1 + rmsRow 0 q.1 + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i))
          - rmsRow 0 (q.1 + rmsRow 0 q.1
            + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i)))
          + rmsRow 0 ((q.1 + rmsRow 0 q.1
              + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i))
            - rmsRow 0 (q.1 + rmsRow 0 q.1
              + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i)))
          = q.1 + rmsRow 0 q.1
            + ∑ i, ω i • ((rmsRow 0 q.2 - rmsRow 0 q.1) ᵥ* blockProj e i) := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).eventually_forall_of_forall_eventually
      fun ω _ => ?_
    have a1 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.1.1) ((u₀, u₀), ω) :=
      analyticAt_fst.comp analyticAt_fst
    have a2 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.1.2) ((u₀, u₀), ω) :=
      analyticAt_snd.comp analyticAt_fst
    have a3 : ∀ i, AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.2 i)
        ((u₀, u₀), ω) := fun i => analyticAt_pi_iff.1 analyticAt_snd i
    have a4 := anRms_spr a1 (h0 u₀ hu₀)
    have a5 := anRms_spr a2 (h0 u₀ hu₀)
    have a6 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.1.1 + rmsRow 0 x.1.1
        + ∑ i, x.2 i • ((rmsRow 0 x.1.2 - rmsRow 0 x.1.1) ᵥ* blockProj e i)) ((u₀, u₀), ω) :=
      (a1.fun_add a4).fun_add (Finset.analyticAt_fun_sum _ fun i _ =>
        (a3 i).fun_smul (anVecMul_spr (a5.fun_sub a4) _))
    have a7 : u₀ + rmsRow 0 u₀ + ∑ i, ω i • ((rmsRow 0 u₀ - rmsRow 0 u₀) ᵥ* blockProj e i)
        = u₀ + rmsRow 0 u₀ := by
      simp only [sub_self, zero_vecMul, smul_zero, Finset.sum_const_zero, add_zero]
    have a8 := a6.continuousAt.tendsto
    simp only [a7] at a8
    exact a8.eventually hP
  have hcore := core_sphere_residual (S := {s : T // s ≠ t ∧ sees t s}) hd (h0 u₀ hu₀)
    (P := blockProj e) (sum_blockProj e) (blockProj_ne_zero e) hδ
    hfa hYa hhom (Cd := cd_spr hb e p)
    (Γ := fun s i => kernelProd K ((1 : ℝ) • Q i) (Km i) t s.1)
    (Γd := fun s i => gd_spr hb Q Km 1 p i t s.1)
    (Γ0 := fun i => kernelProd K ((1 : ℝ) • Q i) (Km i) t t)
    (Γd0 := fun i => gd_spr hb Q Km 1 p i t t) ⟨s₁, hs₁, ht₁⟩ (by
      have hΩ1 : ∀ᶠ q : (d → ℝ) × (d → ℝ) in 𝓝 (u₀, u₀), q.1 ∈ Ω ∧ q.2 ∈ Ω :=
        (hΩ.prod hΩ).mem_nhds ⟨hu₀, hu₀⟩
      filter_upwards [hunif, hΩ1] with q hq hqΩ
      rintro ⟨s, hst, hsee⟩ ω hω x hx
      -- the context with the word `q.2` at the token `s` and `q.1` at the others
      have e1 : (Function.update (fun _ => q.1) s q.2 : T → d → ℝ) t = q.1 :=
        Function.update_of_ne (Ne.symm hst) _ _
      have e2 : (Function.update (fun _ => q.1) s q.2 : T → d → ℝ) s = q.2 :=
        Function.update_self _ _ _
      have hwords : ∀ s', (Function.update (fun _ => q.1) s q.2 : T → d → ℝ) s' ∈ Ω := by
        intro s'
        by_cases hs' : s' = s
        · subst hs'; rw [Function.update_self]; exact hqΩ.2
        · rw [Function.update_of_ne hs']; exact hqΩ.1
      obtain ⟨z, hz⟩ : ∃ z : T → d → ℝ, z = Function.update (fun _ => q.1) s q.2 := ⟨_, rfl⟩
      rw [← hz] at e1 e2 hwords
      have hmem := pairWeight_mem_spr (sees := sees) t s hω
      obtain ⟨⟨a, ha⟩, -⟩ := hall (z, pairWeight sees t s ω) hwords hmem t
      obtain ⟨h2, h3⟩ := h1_pair_spr (sees := sees) e z (Ne.symm hst) hsee ω
      rw [e1, e2, ← hx] at h2
      have h4 := (kk_pair_spr hb e θ' Q Km 1 z (Ne.symm hst) hsee ω p (fun s => δ (z s))).1
      obtain ⟨a', ha'⟩ := hwide (h1_spr sees e (z, pairWeight sees t s ω)) (fun s' => by
        by_cases hs' : s' = t
        · subst hs'
          rw [h2, hx]
          exact hq ω fun i _ => hω i
        · rw [h3 s' hs']
          exact hPw _ (hwords s')) t
      rw [h2] at ha'
      rw [ha', e1, e2] at h4
      refine ⟨a - a', ?_⟩
      rw [h2] at ha
      change kk_spr hb e θ' Q Km 1 (z, pairWeight sees t s ω) p (fun s => δ (z s)) t + _ = _ at ha
      rw [h4] at ha
      rw [fderiv_rmsRow_spr (h0 _ hqΩ.1), fderiv_rmsRow_spr (h0 _ hqΩ.2), sub_smul, ← ha, lw_spr]
      abel)
  obtain ⟨μ, -, hCd, hΓd, hfμ⟩ := hcore
  refine ⟨⟨μ, hCd⟩, fun s hst hsee i => hΓd ⟨s, hst, hsee⟩ i, ?_⟩
  refine mem_sphereDirs_spr hd (fun ℓ => hf ℓ.succ) θ' p.tail hv₀ ?_
  have hrow : ∀ (R : (d → ℝ) → Prop), (∀ᶠ v in 𝓝 (u₀ + rmsRow 0 u₀), R v) →
      ∀ᶠ x : Matrix T d ℝ in 𝓝 (rowsEq T (u₀ + rmsRow 0 u₀)), ∀ s, R (x s) := fun R hR =>
    eventually_all.2 fun s =>
      ((continuous_apply (A := fun _ : T => d → ℝ) s).tendsto
        (rowsEq T (u₀ + rmsRow 0 u₀))).eventually hR
  filter_upwards [hrow _ hP, hrow _ hfμ] with x hx1 hx2 s
  obtain ⟨a, ha⟩ := hwide x hx1 s
  obtain ⟨a₁, ha₁⟩ := hfst (x s) (hx1 s) s
  obtain ⟨a₂, ha₂⟩ := hfst (x s) (hx1 s) t
  obtain ⟨a₃, ha₃⟩ := hx2 s
  refine ⟨a₁ - a₂ + a₃ + a, ?_⟩
  rw [ha, add_smul, add_smul, sub_smul, ← ha₁, ← ha₂, ← ha₃]
  abel

end Count

/-! ### The dimension of what is left -/

section Finrank

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The directions of the read and the write of the first block, and those of the later blocks. -/
private def splitL_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) :
    Params A (Fin 0) dOut →ₗ[ℝ]
      (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) × Params A.tail (Fin 0) dOut where
  toFun p := (((p.read 0).submatrix id hb.er.symm, (p.write 0).submatrix hb.ew.symm id), p.tail)
  map_add' p q := Prod.ext rfl (tail_add_spr p q)
  map_smul' c p := Prod.ext rfl (tail_smul_spr c p)

omit [DecidableEq T] [DecidableEq d] [Fintype dOut] [DecidableEq dOut] [DecidableEq H]
  [DecidableEq dh] [Fintype d] in
private theorem splitL_injective_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) :
    Function.Injective (splitL_spr (dOut := dOut) hb) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 : p.tail = q.tail := congrArg Prod.snd h
  have hD : p.D = q.D := congrArg (fun x : Params A.tail (Fin 0) dOut => x.D) h2
  have hr0 : (p.read 0).submatrix id hb.er.symm = (q.read 0).submatrix id hb.er.symm :=
    congrArg Prod.fst h1
  have hw0 : (p.write 0).submatrix hb.ew.symm id = (q.write 0).submatrix hb.ew.symm id :=
    congrArg Prod.snd h1
  refine Params.ext' (Subsingleton.elim _ _) (fun ℓ => ?_) (fun ℓ => ?_) hD
  · refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · ext i j
      have h3 := congrFun (congrFun hr0 i) (hb.er j)
      simpa using h3
    · exact congrFun (congrArg Params.read h2) ℓ
  · refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · ext i j
      have h3 := congrFun (congrFun hw0 (hb.ew i)) j
      simpa using h3
    · exact congrFun (congrArg Params.write h2) ℓ

/-- The direction of a score matrix, as a linear map of the direction of the read. -/
private noncomputable def scL_spr (K : T → T → Matrix dh dh ℝ) (Q Km : H → Matrix d dh ℝ)
    (i : H) (t s : T) :
    (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) →ₗ[ℝ] Matrix d d ℝ where
  toFun q := kernelProd K (headPart Sum.inl q.1 i) (Km i) t s
    + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) q.1 i) t s
  map_add' q q' := by
    have h1 : ∀ f : dh → dh ⊕ (dh ⊕ dh),
        headPart f (q + q').1 i = headPart f q.1 i + headPart f q'.1 i := fun _ => rfl
    simp only [kernelProd, h1, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, smul_add]
    abel
  map_smul' c q := by
    have h1 : ∀ f : dh → dh ⊕ (dh ⊕ dh), headPart f (c • q).1 i = c • headPart f q.1 i :=
      fun _ => rfl
    simp only [kernelProd, h1, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
      RingHom.id_apply, smul_add]
    rw [smul_comm c, smul_comm c]

/-- The direction of the product `C_i`, as a linear map. -/
private def cdL_spr (e : d ≃ H × dh) (i : H) :
    (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) →ₗ[ℝ] Matrix d d ℝ where
  toFun q := headPart (Sum.inr ∘ Sum.inr) q.1 i * (blockVal e i)ᵀ
    + blockVal e i * headOutPart q.2 i
  map_add' q q' := by
    have h1 : headPart (Sum.inr ∘ Sum.inr) (q + q').1 i
        = headPart (Sum.inr ∘ Sum.inr) q.1 i + headPart (Sum.inr ∘ Sum.inr) q'.1 i := rfl
    have h2 : headOutPart (q + q').2 i = headOutPart q.2 i + headOutPart q'.2 i := rfl
    rw [h1, h2, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c q := by
    have h1 : headPart (Sum.inr ∘ Sum.inr) (c • q).1 i
        = c • headPart (Sum.inr ∘ Sum.inr) q.1 i := rfl
    have h2 : headOutPart (c • q).2 i = c • headOutPart q.2 i := rfl
    rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add]

/-- The directions of the one change of basis: `Y` antisymmetric and a scale `μ`. -/
private def cobL_spr (A : Arch T d (L + 1)) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    (ι : d ↪ dOut) :
    antisymmetric d × ℝ →ₗ[ℝ]
      (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) × Params A.tail (Fin 0) dOut where
  toFun p := ((Matrix.of fun a j => Sum.elim (fun m => ((p.1 : Matrix d d ℝ) * Q j.1) a m)
      (Sum.elim (fun m => ((p.1 : Matrix d d ℝ) * Km j.1) a m)
        fun m => ((p.1 : Matrix d d ℝ) * blockVal e j.1) a m) j.2,
      Matrix.of fun q a => ((blockVal e q.1)ᵀ
        * (p.2 • (1 : Matrix d d ℝ) - (p.1 : Matrix d d ℝ))) q.2 a),
    ⟨0, fun _ => 0, fun _ => 0, (p.1 : Matrix d d ℝ) * sel_spr ι⟩)
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Params.ext' (add_zero 0).symm
      (fun _ => (add_zero 0).symm) (fun _ => (add_zero 0).symm) ?_)
    · ext a ⟨i, j | j | j⟩
      · exact congrFun (congrFun (Matrix.add_mul (p.1 : Matrix d d ℝ) q.1 (Q i)) a) j
      · exact congrFun (congrFun (Matrix.add_mul (p.1 : Matrix d d ℝ) q.1 (Km i)) a) j
      · exact congrFun (congrFun (Matrix.add_mul (p.1 : Matrix d d ℝ) q.1 (blockVal e i)) a) j
    · ext ⟨i, j⟩ a
      have h1 : (p + q).2 • (1 : Matrix d d ℝ) - ((p + q).1 : Matrix d d ℝ)
          = (p.2 • (1 : Matrix d d ℝ) - (p.1 : Matrix d d ℝ))
            + (q.2 • (1 : Matrix d d ℝ) - (q.1 : Matrix d d ℝ)) := by
        rw [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      show ((blockVal e i)ᵀ * ((p + q).2 • (1 : Matrix d d ℝ) - ((p + q).1 : Matrix d d ℝ))) j a = _
      rw [h1, Matrix.mul_add]
      rfl
    · exact Matrix.add_mul _ _ _
  map_smul' c p := by
    refine Prod.ext (Prod.ext ?_ ?_) (Params.ext' (smul_zero c).symm
      (fun _ => (smul_zero c).symm) (fun _ => (smul_zero c).symm) ?_)
    · ext a ⟨i, j | j | j⟩
      · exact congrFun (congrFun (Matrix.smul_mul c (p.1 : Matrix d d ℝ) (Q i)) a) j
      · exact congrFun (congrFun (Matrix.smul_mul c (p.1 : Matrix d d ℝ) (Km i)) a) j
      · exact congrFun (congrFun (Matrix.smul_mul c (p.1 : Matrix d d ℝ) (blockVal e i)) a) j
    · ext ⟨i, j⟩ a
      have h1 : (c • p).2 • (1 : Matrix d d ℝ) - ((c • p).1 : Matrix d d ℝ)
          = c • (p.2 • (1 : Matrix d d ℝ) - (p.1 : Matrix d d ℝ)) := by
        rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_sub, smul_eq_mul, mul_smul]
      show ((blockVal e i)ᵀ * ((c • p).2 • (1 : Matrix d d ℝ) - ((c • p).1 : Matrix d d ℝ))) j a = _
      rw [h1, Matrix.mul_smul]
      rfl
    · exact Matrix.smul_mul _ _ _

omit [Fintype T] [DecidableEq T] [Fintype dOut] [Fintype H] in
private theorem scL_cob_spr (A : Arch T d (L + 1)) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    (ι : d ↪ dOut) (Y : antisymmetric d) (μ : ℝ) (i : H) (t s : T) :
    scL_spr K Q Km i t s (cobL_spr A e Q Km ι (Y, μ)).1
      = (Y : Matrix d d ℝ) * kernelProd K (Q i) (Km i) t s
        + kernelProd K (Q i) (Km i) t s * (Y : Matrix d d ℝ)ᵀ := by
  have h1 : headPart Sum.inl (cobL_spr A e Q Km ι (Y, μ)).1.1 i = (Y : Matrix d d ℝ) * Q i := rfl
  have h2 : headPart (Sum.inr ∘ Sum.inl) (cobL_spr A e Q Km ι (Y, μ)).1.1 i
      = (Y : Matrix d d ℝ) * Km i := rfl
  show kernelProd K (headPart Sum.inl (cobL_spr A e Q Km ι (Y, μ)).1.1 i) (Km i) t s
    + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) (cobL_spr A e Q Km ι (Y, μ)).1.1 i) t s = _
  rw [h1, h2]
  simp only [kernelProd, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

omit [Fintype T] [DecidableEq T] [Fintype dOut] in
private theorem cdL_cob_spr (A : Arch T d (L + 1)) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    (ι : d ↪ dOut) (Y : antisymmetric d) (μ : ℝ) (i : H) :
    cdL_spr e i (cobL_spr A e Q Km ι (Y, μ)).1
      = blockProj e i * (μ • (1 : Matrix d d ℝ) - (Y : Matrix d d ℝ))
        + (Y : Matrix d d ℝ) * blockProj e i := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) (cobL_spr A e Q Km ι (Y, μ)).1.1 i
      = (Y : Matrix d d ℝ) * blockVal e i := rfl
  have h2 : headOutPart (cobL_spr A e Q Km ι (Y, μ)).1.2 i
      = (blockVal e i)ᵀ * (μ • (1 : Matrix d d ℝ) - (Y : Matrix d d ℝ)) := rfl
  show headPart (Sum.inr ∘ Sum.inr) (cobL_spr A e Q Km ι (Y, μ)).1.1 i * (blockVal e i)ᵀ
    + blockVal e i * headOutPart (cobL_spr A e Q Km ι (Y, μ)).1.2 i = _
  rw [h1, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (blockVal e i), blockVal_mul_transpose, add_comm]

omit [DecidableEq T] in
/-- **The dimension of the directions that the conditions leave.** -/
private theorem finrank_sol_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ) (ι : d ↪ dOut) {t s₁ s₂ : T}
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hQ : ∀ i, (Q i).rank = Fintype.card dh) (hKm : ∀ i, (Km i).rank = Fintype.card dh) {r : ℕ}
    (hgood : Module.finrank ℝ (sphereDirs A.tail θ') ≤ r)
    (Sol : Submodule ℝ (Params A (Fin 0) dOut))
    (hSol : ∀ p ∈ Sol, p.D.submatrix id ι ∈ antisymmetric d ∧
      p.D = p.D.submatrix id ι * sel_spr ι ∧
      (∃ μ : ℝ, ∀ i, cd_spr hb e p i
        = blockProj e i * (μ • (1 : Matrix d d ℝ) - p.D.submatrix id ι)
          + p.D.submatrix id ι * blockProj e i) ∧
      (∀ s, s = s₁ ∨ s = s₂ → ∀ i, gd_spr hb Q Km 1 p i t s
        = p.D.submatrix id ι * kernelProd K ((1 : ℝ) • Q i) (Km i) t s
          + kernelProd K ((1 : ℝ) • Q i) (Km i) t s * (p.D.submatrix id ι)ᵀ) ∧
      (⟨0, p.tail.read, p.tail.write, 0⟩ : Params A.tail (Fin 0) dOut) ∈ sphereDirs A.tail θ') :
    Module.finrank ℝ Sol ≤ (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  -- the symmetries inside the heads
  let U : Submodule ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :=
    ⨅ i, (LinearMap.ker (scL_spr K Q Km i t s₁) ⊓ LinearMap.ker (scL_spr K Q Km i t s₂))
      ⊓ LinearMap.ker (cdL_spr e i)
  have hUmem : ∀ q, q ∈ U ↔ ∀ i, (scL_spr K Q Km i t s₁ q = 0 ∧ scL_spr K Q Km i t s₂ q = 0)
      ∧ cdL_spr e i q = 0 := fun q => by
    simp only [U, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
  have hU := finrank_headDirections_le e K t s₁ s₂ R hR hK1 hK2 Q Km hQ hKm U (fun q hq i => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hUmem q).1 hq i
    refine ⟨fun s hs => ?_, h3⟩
    rcases hs with rfl | rfl
    · exact h1
    · exact h2)
  -- the change of basis
  have hC : Module.finrank ℝ (LinearMap.range (cobL_spr A e Q Km ι))
      ≤ Fintype.card d * (Fintype.card d - 1) / 2 + 1 := by
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self]
  -- every direction is a sum of the three kinds
  have hle : Sol.map (splitL_spr hb) ≤ LinearMap.range (cobL_spr A e Q Km ι)
      ⊔ (U.map (LinearMap.inl ℝ _ (Params A.tail (Fin 0) dOut))
        ⊔ (sphereDirs A.tail θ').map (LinearMap.inr ℝ _ _)) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hY, hD, ⟨μ, hμ⟩, hΓ, hψ⟩ := hSol p hp
    obtain ⟨Y, hYdef⟩ : ∃ Y : antisymmetric d, Y = ⟨p.D.submatrix id ι, hY⟩ := ⟨_, rfl⟩
    have hYc : (Y : Matrix d d ℝ) = p.D.submatrix id ι := by rw [hYdef]
    rw [← hYc] at hD hμ hΓ
    refine Submodule.mem_sup.2 ⟨_, ⟨(Y, μ), rfl⟩, splitL_spr hb p - cobL_spr A e Q Km ι (Y, μ), ?_,
      add_sub_cancel _ _⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨(splitL_spr hb p).1 - (cobL_spr A e Q Km ι (Y, μ)).1, ?_, rfl⟩,
      _, ⟨_, hψ, rfl⟩, ?_⟩
    · refine (hUmem _).2 fun i => ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := hΓ s₁ (Or.inl rfl) i
        rw [one_smul] at h1
        have h2 : scL_spr K Q Km i t s₁ (splitL_spr hb p).1 = gd_spr hb Q Km 1 p i t s₁ := by
          rw [gd_spr, one_smul]; rfl
        rw [map_sub, scL_cob_spr, h2, h1, sub_self]
      · have h1 := hΓ s₂ (Or.inr rfl) i
        rw [one_smul] at h1
        have h2 : scL_spr K Q Km i t s₂ (splitL_spr hb p).1 = gd_spr hb Q Km 1 p i t s₂ := by
          rw [gd_spr, one_smul]; rfl
        rw [map_sub, scL_cob_spr, h2, h1, sub_self]
      · have h2 : cdL_spr e i (splitL_spr hb p).1 = cd_spr hb e p i := rfl
        rw [map_sub, cdL_cob_spr, h2, hμ i, sub_self]
    · refine Prod.ext ?_ (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_)
      · exact add_zero _
      · exact Subsingleton.elim _ _
      · show 0 + p.tail.read ℓ = p.tail.read ℓ + -0
        rw [zero_add, neg_zero, add_zero]
      · show 0 + p.tail.write ℓ = p.tail.write ℓ + -0
        rw [zero_add, neg_zero, add_zero]
      · show (0 : Matrix d dOut ℝ) + 0 = p.D + -((Y : Matrix d d ℝ) * sel_spr ι)
        rw [← hD, add_neg_cancel, add_zero]
  have h1 : Module.finrank ℝ Sol = Module.finrank ℝ (Sol.map (splitL_spr hb)) :=
    (Submodule.equivMapOfInjective _ (splitL_injective_spr hb) _).finrank_eq
  have h2 := Submodule.finrank_mono hle
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (cobL_spr A e Q Km ι))
    (U.map (LinearMap.inl ℝ _ (Params A.tail (Fin 0) dOut))
      ⊔ (sphereDirs A.tail θ').map (LinearMap.inr ℝ _ _))
  have h4 := Submodule.finrank_add_le_finrank_add_finrank
    (U.map (LinearMap.inl ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ)
      (Params A.tail (Fin 0) dOut)))
    ((sphereDirs A.tail θ').map (LinearMap.inr ℝ _ _))
  have h5 := Submodule.finrank_map_le (LinearMap.inl ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ
    × Matrix (H × dh) d ℝ) (Params A.tail (Fin 0) dOut)) U
  have h6 := Submodule.finrank_map_le (LinearMap.inr ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ
    × Matrix (H × dh) d ℝ) (Params A.tail (Fin 0) dOut)) (sphereDirs A.tail θ')
  omega

end Finrank

/-! ### The table of words -/

section Tables

open Filter Topology

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The conditions of the contexts on the directions of the weights. -/
private noncomputable def tN_spr (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (ι : d ↪ dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) :
    Params A (Fin 0) dOut →L[ℝ] (T → dOut → ℝ) :=
  LinearMap.toContinuousLinearMap (ctxL_spr e θ' ι Dt a z ∘ₗ LinearMap.inl ℝ _ _)

/-- The conditions of the contexts on the directions of the words. -/
private noncomputable def tM_spr (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (ι : d ↪ dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (a : ℤ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) :
    (T → d → ℝ) →L[ℝ] (T → dOut → ℝ) :=
  LinearMap.toContinuousLinearMap (ctxL_spr e θ' ι Dt a z ∘ₗ LinearMap.inr ℝ _ _)

/-- The attention weights in the network, as a function of the words of a context. -/
private noncomputable def wf_spr (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (Q Km : H → Matrix d dh ℝ) (lam : ℝ)
    (h : T → d → ℝ) : H → OffDiag sees → ℝ :=
  firstWeights sees K b Q Km lam (chi0 true (Matrix.of h))

private theorem laurent_pair_spr {Z E : Type*} [AddCommGroup E] [Module ℝ E] (Φ : ℤ → Z → E)
    (lam : ℝ) (z : Z) :
    laurentSum ({0, 1} : Finset ℤ) Φ lam z = lam ^ (0 : ℤ) • Φ 0 z + lam ^ (1 : ℤ) • Φ 1 z := by
  rw [laurentSum, Finset.sum_pair (zero_ne_one)]

omit [Fintype dh] [DecidableEq dh] in
private theorem laurent_ctx_spr (e : d ≃ H × dh) (θ' : Params A.tail (Fin 0) dOut)
    (ι : d ↪ dOut)
    (Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ))
    (lam : ℝ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (p : Params A (Fin 0) dOut)
    (δ : T → d → ℝ) :
    laurentSum ({0, 1} : Finset ℤ) (tN_spr e θ' ι Dt) lam z p
        + laurentSum ({0, 1} : Finset ℤ) (tM_spr e θ' ι Dt) lam z δ
      = lam ^ (0 : ℤ) • ctxL_spr e θ' ι Dt 0 z (p, δ)
        + lam ^ (1 : ℤ) • ctxL_spr e θ' ι Dt 1 z (p, δ) := by
  have h1 : ∀ a, ctxL_spr e θ' ι Dt a z (p, δ)
      = tN_spr e θ' ι Dt a z p + tM_spr e θ' ι Dt a z δ := by
    intro a
    have h2 : ((p, δ) : Params A (Fin 0) dOut × (T → d → ℝ)) = (p, 0) + (0, δ) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [h2, map_add]
    rfl
  rw [laurent_pair_spr, laurent_pair_spr, h1, h1]
  simp only [_root_.add_apply, _root_.smul_apply, smul_add]
  abel

variable (hb : IsAttentionPosBlock A 0 sees H dh K b)

/-- **The table.** For some `λ` and every large enough vocabulary there is a table of words near
`e₀` for which the conditions leave only the dimension of the count. -/
private theorem table_spr (hd : 2 ≤ Fintype.card d) [Nonempty dh]
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hrefl : ∀ t, sees t t) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ) (ι : d ↪ dOut) {t s₁ s₂ : T}
    (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hQ : ∀ i, (Q i).rank = Fintype.card dh) (hKm : ∀ i, (Km i).rank = Fintype.card dh)
    (hind : ∀ t s, t ≠ s → LinearIndependent ℚ
        (Sum.elim (fun i => kernelProd K (Q i) (Km i) t s)
          fun i => (kernelProd K (Q i) (Km i) s t)ᵀ)) {r : ℕ}
    (hgood : Module.finrank ℝ (sphereDirs A.tail θ') ≤ r)
    {Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ)}
    (hDt : ∀ a q, AnalyticOnNhd ℝ (fun p => Dt a p q) Set.univ)
    (hDt2 : ∀ lam p q, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a p) q
      = firstDir hb e Q Km lam p q)
    {e₀ : d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ u ∈ Metric.ball e₀ ρ, u ≠ 0)
    (hh : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Metric.ball e₀ ρ) →
      z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s, h1_spr sees e z s ≠ 0) :
    ∃ (lam : ℝ) (m₀ : ℕ), ∀ (V : Type) [Fintype V], m₀ ≤ Fintype.card V →
      ∃ x : V → d → ℝ, (∀ v, x v ∈ Metric.ball e₀ ρ) ∧
        Module.finrank ℝ (tableSol ({0, 1} : Finset ℤ) (tN_spr e θ' ι Dt) (tM_spr e θ' ι Dt)
          (fun u => LinearMap.toContinuousLinearMap (wordN_spr hb e θ' ι t u))
          (fun u => LinearMap.toContinuousLinearMap (wordM_spr u))
          (wf_spr sees K b Q Km) lam x)
          ≤ (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r
            + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  have hΩ : IsOpen (Metric.ball e₀ ρ) := Metric.isOpen_ball
  have c0 : c0_spr 0 = 1 := ite_eq_left rfl
  have c1 : c0_spr 1 = 0 := ite_eq_right one_ne_zero
  -- the factor of the elimination, as a Laurent polynomial
  have hgsum : ∀ (lam : ℝ) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)),
      laurentSum ({0, 1} : Finset ℤ) (fun a z => c0_spr a * gf_spr sees e t z) lam z
        = gf_spr sees e t z := by
    intro lam z
    rw [laurent_pair_spr, c0, c1, zpow_zero, one_smul, zero_mul, smul_zero, add_zero, one_mul]
  -- the elimination of the word at the token `t`
  have helim : ∀ (lam : ℝ) (Ω' : Set (d → ℝ)), Ω' ⊆ Metric.ball e₀ ρ → ∀ h : T → d → ℝ,
      (∀ s, h s ∈ Ω') → ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      ∀ (p : Params A (Fin 0) dOut) (δ : T → d → ℝ),
      (∀ s, LinearMap.toContinuousLinearMap (wordN_spr hb e θ' ι t (h s)) p
        + LinearMap.toContinuousLinearMap (wordM_spr (h s)) (δ s) = 0) →
      laurentSum ({0, 1} : Finset ℤ) (tN_spr e θ' ι Dt) lam (h, y) p
        + laurentSum ({0, 1} : Finset ℤ) (tM_spr e θ' ι Dt) lam (h, y) δ = 0 →
      gf_spr sees e t (h, y) • δ t = lam ^ (0 : ℤ) • elimE_spr hb e θ' ι t Dt 0 (h, y) p
        + lam ^ (1 : ℤ) • elimE_spr hb e θ' ι t Dt 1 (h, y) p := by
    intro lam Ω' hsub h hh' y hy p δ hw hc
    rw [laurent_ctx_spr] at hc
    exact elim_spr hb e θ' ι t Dt lam (h, y) (fun s => h0 _ (hsub (hh' s)))
      (hh (h, y) (fun s => hsub (hh' s)) hy t) p δ hw (congrFun hc t)
  have hrows : AnalyticOnNhd ℝ (fun h : T → d → ℝ => (chi0 true (Matrix.of h) : Matrix T d ℝ))
      {h | ∀ s, h s ∈ Metric.ball e₀ ρ} := by
    intro h hh'
    exact anRmsNorm_spr (anOf_spr (f := fun h : T → d → ℝ => h)
      fun s => analyticAt_pi_iff.1 analyticAt_id s) fun s => h0 _ (hh' s)
  have key := exists_table (T := T) (X₀ := d → ℝ) (Y := H → OffDiag sees → ℝ)
    (W₀ := Params A (Fin 0) dOut) (P := d → ℝ) (F := T → dOut → ℝ) (F₀ := d → ℝ)
    (Ω := Metric.ball e₀ ρ) hΩ (convex_ball _ _) ⟨e₀, Metric.mem_ball_self hρ⟩
    (W := Metric.ball (0 : H → OffDiag sees → ℝ) 2) Metric.isOpen_ball (convex_ball _ _)
    ⟨0, Metric.mem_ball_self two_pos⟩ (wf := wf_spr sees K b Q Km)
    (Eventually.of_forall fun lam h _ => firstWeights_mem_ball K b Q Km lam _)
    (Eventually.of_forall fun lam h hh' =>
      (analyticOnNhd_firstWeights K b Q Km lam _ (Set.mem_univ _)).comp (hrows h hh'))
    (fun m 𝒱 _ c hinj hpair => freeFamily_wordWeights true hd sees hrefl
      (fun i => kernelProd K (Q i) (Km i)) b hind hΩ h0 m 𝒱 c hinj hpair)
    (S := {0, 1}) (N := tN_spr e θ' ι Dt) (M := tM_spr e θ' ι Dt)
    (fun a _ z hz => anClm_spr fun p =>
      anCtx_spr hf e θ' hDt ι a (fun s => h0 _ (hz.1 s)) (hh z hz.1 hz.2) (p, 0))
    (fun a _ z hz => anClm_spr fun δ =>
      anCtx_spr hf e θ' hDt ι a (fun s => h0 _ (hz.1 s)) (hh z hz.1 hz.2) (0, δ))
    (N₀ := fun u => LinearMap.toContinuousLinearMap (wordN_spr hb e θ' ι t u))
    (M₀ := fun u => LinearMap.toContinuousLinearMap (wordM_spr u))
    (fun u hu => anClm_spr fun p =>
      anDn_spr analyticAt_id (anXw_spr hf e θ' hb ι t analyticAt_id (h0 u hu) p) (h0 u hu))
    (fun u hu => anClm_spr fun δ => anDn_spr analyticAt_id
      (analyticAt_const.fun_add (anDn_spr analyticAt_id analyticAt_const (h0 u hu))) (h0 u hu))
    t (S' := {0, 1}) (g := fun a z => c0_spr a * gf_spr sees e t z)
    (E := fun a z => LinearMap.toContinuousLinearMap (elimE_spr hb e θ' ι t Dt a z))
    (fun a _ z hz => analyticAt_const.fun_mul (anGf_spr e t fun s => h0 _ (hz.1 s)).2)
    (fun a _ z hz => anClm_spr fun p =>
      anElim_spr hf e θ' hDt hb ι t a (fun s => h0 _ (hz.1 s)) (hh z hz.1 hz.2) p)
    (fun lam _ h hh' y hy p δ hw hc => by
      rw [hgsum, laurent_pair_spr]
      exact helim lam _ subset_rfl h hh' y hy p δ hw hc)
    (lam₁ := 1) one_pos (by
      obtain ⟨z, hz, hy, hg⟩ := exists_factor_spr (sees := sees) hd e h1 ht1 hΩ
        ⟨e₀, Metric.mem_ball_self hρ⟩ h0
      exact ⟨z.1, z.2, hz, hy, by rw [hgsum]; exact hg⟩)
    (r := (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) (by
      intro Ω' hsub hΩ' hne
      refine finrank_sol_spr hb e θ' Q Km ι hR hK1 hK2 hQ hKm hgood _ fun p hp => ?_
      obtain ⟨δ, hw, hc⟩ := hp
      have h0' : ∀ u ∈ Ω', u ≠ 0 := fun u hu => h0 u (hsub hu)
      have hh' : ∀ z : (T → d → ℝ) × (H → OffDiag sees → ℝ), (∀ s, z.1 s ∈ Ω') →
          z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 → ∀ s, h1_spr sees e z s ≠ 0 :=
        fun z hz hy => hh z (fun s => hsub (hz s)) hy
      -- the directions of the words are analytic near a word of `Ω'`
      obtain ⟨u₀, hu₀, hδ⟩ := exists_analytic_spr hd hf hb e θ' ι hDt h1 ht1 hΩ' hne h0' hh' p δ
        (fun z hz hy => by
          have h3 := helim 1 Ω' hsub z.1 hz z.2 hy p (fun s => δ (z.1 s)) (fun s => hw _ (hz s))
            (hc z.1 hz z.2 hy)
          rw [_root_.one_zpow, _root_.one_zpow, one_smul, one_smul] at h3
          exact h3)
      obtain ⟨g1, g2, g3, g4, g5⟩ := count_spr hb e θ' Q Km hd hf ι h1 ht1 hΩ' h0' hh' p δ hu₀ hδ
        (fun z hz hy s => by
          have h3 := hc z.1 hz z.2 hy
          rw [laurent_ctx_spr] at h3
          rw [← ctx_sum_spr hb e θ' Q Km hDt2]
          exact congrFun h3 s)
      refine ⟨g1, g2, g3, fun s hs i => ?_, g5⟩
      rcases hs with rfl | rfl
      · exact g4 _ h1 ht1 i
      · exact g4 _ h2 ht2 i)
  obtain ⟨lam, hlam⟩ := key.exists
  exact ⟨lam, hlam⟩

end Tables

/-! ### From the table to the network -/

section Bridge

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [DecidableEq dOut] {A : Arch T d (L + 1)} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} {V : Type} [Fintype V] [DecidableEq V]

/-- The weights with the table `x`, the chosen first block and the later blocks of `θ'`. -/
private noncomputable def theta_spr (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ) (ι : d ↪ dOut) (lam : ℝ)
    (x : V → d → ℝ) : Params A V dOut where
  E := Matrix.of x
  read := Fin.cases (firstRead hb e Q Km lam) θ'.read
  write := Fin.cases (firstWrite hb e) θ'.write
  D := sel_spr ι

/-- The directions of the weights without the table, and those of the words. -/
private def outL_spr : Params A V dOut →ₗ[ℝ] Params A (Fin 0) dOut × (V → d → ℝ) where
  toFun η := (⟨0, η.read, η.write, η.D⟩, fun v => η.E v)
  map_add' _ _ := Prod.ext (Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) rfl) rfl
  map_smul' c _ := Prod.ext (Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) rfl) rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dOut] [DecidableEq V] [Fintype d]
  [Fintype dOut] [Fintype V] in
private theorem outL_injective_spr :
    Function.Injective (outL_spr (A := A) (dOut := dOut) (V := V)) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 : (fun v => p.E v) = fun v => q.E v := congrArg Prod.snd h
  have h3 : p.read = q.read := congrArg (fun x : Params A (Fin 0) dOut => x.read) h1
  have h4 : p.write = q.write := congrArg (fun x : Params A (Fin 0) dOut => x.write) h1
  have h5 : p.D = q.D := congrArg (fun x : Params A (Fin 0) dOut => x.D) h1
  exact Params.ext' h2 (fun ℓ => congrFun h3 ℓ) (fun ℓ => congrFun h4 ℓ) h5

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
  (θ' : Params A.tail (Fin 0) dOut) (Q Km : H → Matrix d dh ℝ) (ι : d ↪ dOut) (lam : ℝ)
  (x : V → d → ℝ)

omit [DecidableEq V] in
/-- `h_1` of the network is `h_1` of the table, with the attention weights of the network. -/
private theorem hOneP_theta_spr (hrefl : ∀ t, sees t t) (c : T → V) :
    hOneP_spr A c (theta_spr hb e θ' Q Km ι lam x)
      = h1_spr sees e (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c)) := by
  have h1 := firstBlock_eq hb hrefl e Q Km lam (rmsNorm 0 (Matrix.of (x ∘ c)))
  have h2 : hOneP_spr A c (theta_spr hb e θ' Q Km ι lam x) = Matrix.of (x ∘ c)
      + A.f 0 (rmsNorm 0 (Matrix.of (x ∘ c)) * firstRead hb e Q Km lam) * firstWrite hb e := rfl
  rw [h2, h1]
  rfl

omit [DecidableEq V] in
/-- **The limit of the network is the system of the table.** -/
private theorem mem_table_spr (hrefl : ∀ t, sees t t)
    {Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
      ((Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) →L[ℝ] Matrix T d ℝ)}
    (hDt2 : ∀ lam p q, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a p) q
      = firstDir hb e Q Km lam p q)
    (hDt3 : ∀ lam n, fderiv ℝ
        (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
          A.f 0 (q.1 * q.2.1) * q.2.2) (n, firstRead hb e Q Km lam, firstWrite hb e)
        = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a (n, firstWeights sees K b Q Km lam n))
    (t : T) (h0 : ∀ v, x v ≠ 0)
    (h1 : ∀ (c : T → V) s, h1_spr sees e (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c)) s ≠ 0)
    (η : Params A V dOut)
    (hη : ∀ c : T → V, limit_spr A c (theta_spr hb e θ' Q Km ι lam x) η = 0) :
    outL_spr η ∈ tableSol ({0, 1} : Finset ℤ) (tN_spr e θ' ι Dt) (tM_spr e θ' ι Dt)
      (fun u => LinearMap.toContinuousLinearMap (wordN_spr hb e θ' ι t u))
      (fun u => LinearMap.toContinuousLinearMap (wordM_spr u))
      (wf_spr sees K b Q Km) lam x := by
  -- the conditions of all rows of all contexts
  have hrow : ∀ (c : T → V) (s : T), rowCond_spr (sel_spr ι) η.D
      (h1_spr sees e (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c)) s)
      (kk_spr hb e θ' Q Km lam (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c)) (outL_spr η).1
        ((outL_spr η).2 ∘ c) s) = 0 := by
    intro c s
    refine rowCond_of_net_spr _ _ (h1 c s) _ ?_
    -- the direction of `h_1`
    have h2 : (rmsNorm 0 (Matrix.of (x ∘ c)) : Matrix T d ℝ)
        = rmsNorm 0 (rowsCLM_spr A c (theta_spr hb e θ' Q Km ι lam x)) := rfl
    have h3 : fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ)
        (rowsCLM_spr A c (theta_spr hb e θ' Q Km ι lam x)) (rowsCLM_spr A c η)
        = Matrix.of fun s => dn_spr ((x ∘ c) s) (((outL_spr η).2 ∘ c) s) :=
      funext fun s => fderiv_rmsNorm_row_spr _ _ (fun s => h0 (c s)) s
    have h4 : fderiv ℝ (blockFn_spr A) (rmsNorm 0 (rowsCLM_spr A c
          (theta_spr hb e θ' Q Km ι lam x)), (theta_spr hb e θ' Q Km ι lam x).read 0,
          (theta_spr hb e θ' Q Km ι lam x).write 0)
        = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a (rmsNorm 0 (Matrix.of (x ∘ c)),
          wf_spr sees K b Q Km lam (x ∘ c)) := hDt3 lam (rmsNorm 0 (Matrix.of (x ∘ c)))
    have h5 : hDot_spr A c (theta_spr hb e θ' Q Km ι lam x) η
        = Matrix.of ((outL_spr η).2 ∘ c) + firstDir hb e Q Km lam
          (rmsNorm 0 (Matrix.of (x ∘ c)), wf_spr sees K b Q Km lam (x ∘ c))
          (Matrix.of fun s => dn_spr ((x ∘ c) s) (((outL_spr η).2 ∘ c) s), η.read 0,
            η.write 0) := by
      rw [hDot_spr, h3, h4, hDt2]
      rfl
    have h6 := hη c
    rw [limit_spr, h5, hOneP_theta_spr hb e θ' Q Km ι lam x hrefl] at h6
    have h7 := congrFun h6 s
    have h8 : ∀ (M : Matrix T d ℝ) (N : Matrix d dOut ℝ), (M * N) s = M s ᵥ* N := fun _ _ => rfl
    have h9 : ∀ M N : Matrix T dOut ℝ, (M + N) s = M s + N s := fun _ _ => rfl
    rw [h9, h8, h8, fderiv_rmsNorm_row_spr _ _ (h1 c)] at h7
    exact h7
  refine ⟨fun v => ?_, fun c => ?_⟩
  · -- a word: the context of equal words
    have h2 := hrow (fun _ => v) t
    obtain ⟨⟨a, ha⟩, -⟩ := of_rowCond_spr ι η.D (h1 (fun _ => v) t) h2
    have h3 : h1_spr sees e (x ∘ fun _ : T => v, wf_spr sees K b Q Km lam (x ∘ fun _ => v)) t
        = x v + rmsRow 0 (x v) := congrFun (h1_const_spr e (x v) _) t
    have h4 : kk_spr hb e θ' Q Km lam
        (x ∘ fun _ : T => v, wf_spr sees K b Q Km lam (x ∘ fun _ => v)) (outL_spr η).1
        ((outL_spr η).2 ∘ fun _ => v) t = _ :=
      kk_const_spr hb e θ' Q Km lam (x v) (wf_spr sees K b Q Km lam (x ∘ fun _ => v))
        (outL_spr η).1 ((outL_spr η).2 v) t
    have hr := ri_pos_spr (h0 v)
    have e1 : rmsRow 0 (x v + rmsRow 0 (x v)) = rmsRow 0 (x v) := by
      rw [phi_eq_spr, rmsRow_smul_spr (by positivity)]
    rw [h3, h4, e1] at ha
    show dn_spr (x v) (xw_spr hb e θ' ι t (x v) (outL_spr η).1)
      + dn_spr (x v) ((outL_spr η).2 v + dn_spr (x v) ((outL_spr η).2 v)) = 0
    rw [← dn_add_spr]
    refine (dn_eq_zero_iff_spr (h0 v) _).2 ⟨a * (1 + ri_spr (x v)), ?_⟩
    rw [mul_smul, ← phi_eq_spr, ← ha, lw_spr, xw_spr]
    have h5 : (outL_spr η).1.D = η.D := rfl
    rw [h5]
    abel
  · -- a context
    rw [laurent_ctx_spr]
    funext s
    have h2 := ctx_sum_spr hb e θ' Q Km hDt2 ι lam (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c))
      (outL_spr η).1 ((outL_spr η).2 ∘ c) s
    exact h2.trans (hrow c s)

end Bridge

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

/-- **With identity skips, for `ε = 0`:** if at the weights `θ'` of the blocks after the first one
the space `sphereDirs` has dimension at most `r`, then for every large enough vocabulary there are
weights at which no hidden state has a zero row at any context and the Jacobian on all contexts has
at least the rank `P - (d (d - 1) / 2 + 1) - r - H (c + d_h²)`. -/
theorem exists_weights_oneHot_residual_zero (A : Arch T d (L + 1)) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (hH : Fintype.card H * Fintype.card dh = Fintype.card d)
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hb : IsAttentionPosBlock A 0 sees H dh K b)
    {t s₁ s₂ : T} (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0) {r : ℕ} (θ' : Params A.tail (Fin 0) dOut)
    (hgood : Module.finrank ℝ (sphereDirs A.tail θ') ≤ r) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, NonzeroOn A (contextBatch T V) θ ∧
        Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 1 θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r
            + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  classical
  have hdn : 0 < Fintype.card H * Fintype.card dh := by omega
  have hdhn : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left hdn)
  -- the choice of the first block, of the readout and of the words
  obtain ⟨e⟩ : Nonempty (d ≃ H × dh) := Fintype.card_eq.1 (by rw [Fintype.card_prod, hH])
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hdOut
  obtain ⟨Q, Km, hQ, hKm, -, -, hind⟩ := exists_queries_keys (H := H) hd hH K hK0 t s₁
    (by rw [hK1]; exact hR)
  obtain ⟨Dt, hDt, hDt2, hDt3⟩ := exists_firstDot hb hrefl e Q Km
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have he₀ : (Pi.single i₀ (1 : ℝ) : d → ℝ) ≠ 0 := fun h => by simpa using congrFun h i₀
  obtain ⟨ρ, hρ, h0, hh⟩ := exists_ball_spr (T := T) (sees := sees) e he₀
  obtain ⟨lam, m₀, htab⟩ := table_spr hb hd hf hrefl e θ' Q Km ι h1 h2 ht1 ht2 hR hK1 hK2 hQ hKm
    hind hgood hDt hDt2 hρ h0 hh
  refine ⟨m₀, fun V _ _ hV => ?_⟩
  obtain ⟨x, hx, hr⟩ := htab V hV
  have hx0 : ∀ v, x v ≠ 0 := fun v => h0 _ (hx v)
  have hx1 : ∀ (c : T → V) s,
      h1_spr sees e (x ∘ c, wf_spr sees K b Q Km lam (x ∘ c)) s ≠ 0 := fun c =>
    hh _ (fun s => hx (c s)) (firstWeights_mem_ball K b Q Km lam _)
  -- the network with small later writes
  obtain ⟨θ, hθ, hrank⟩ := net_spr A hχ hf (theta_spr hb e θ' Q Km ι lam x)
    (fun c s => hx0 (c s))
    (fun c s => by rw [hOneP_theta_spr hb e θ' Q Km ι lam x hrefl]; exact hx1 c s)
    ((tableSol ({0, 1} : Finset ℤ) (tN_spr e θ' ι Dt) (tM_spr e θ' ι Dt)
      (fun u => LinearMap.toContinuousLinearMap (wordN_spr hb e θ' ι t u))
      (fun u => LinearMap.toContinuousLinearMap (wordM_spr u))
      (wf_spr sees K b Q Km) lam x).comap outL_spr)
    (fun η hη => mem_table_spr hb e θ' Q Km ι lam x hrefl hDt2 hDt3 t hx0 hx1 η hη)
  refine ⟨θ, hθ, hrank.trans (Nat.add_le_add_left (le_trans ?_ hr) _)⟩
  -- the directions of the network are determined by those of the table
  rw [(Submodule.equivMapOfInjective _ outL_injective_spr _).finrank_eq]
  exact Submodule.finrank_mono (Submodule.map_comap_le _ _)

end Skips
