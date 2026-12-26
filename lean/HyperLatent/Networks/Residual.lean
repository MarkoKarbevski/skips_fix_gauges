import HyperLatent.Networks.Dense

/-!
# The functional dimension of a residual network (Theorem 2, for abstract layers)

Paper, **Theorem 2** (Nothing else is redundant in latent attention): "Let the layers of a residual
network be MLA, attention, `tanh`, GELU, SwiGLU or GeGLU layers, in any number and order (scope in
Appendix A). For almost all weights, its functional dimension is `Params - d² - layer symmetries`
without normalization and `Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm."

Here the theorem is proved for any layers with the two properties that the proof uses: the
symmetries of the upper bound (`LayerSpec.HasSymmetries`) and a free form at some weights
(`FreeForm`). For the layers of the paper see `HyperLatent/Main.lean`.

* `ae_funDimOf_residualFam_le`: the upper bound, from the flat directions
  `(E Y, (ρ_ℓ Y + v_ℓ)_ℓ, -Y D)`.
* `ae_funDimOf_residualFam`: Theorem 2. The lower bound is the bound of Lemma 12 for `Ċ = 0`, as the
  residual network is the dense network at `C = (1, …, 1)`.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dIn]
  [Fintype dOut] {L : ℕ}

/-! ### Two chain rules -/

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
private theorem hasDerivAt_comp_prod_res {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} {a : ℝ → A} {b : ℝ → B} {a' : A} {b' : B} {r : ℝ}
    (hF : DifferentiableAt ℝ F (a r, b r)) (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) :
    HasDerivAt (fun s => F (a s, b s))
      (fderiv ℝ (fun q => F (q, b r)) (a r) a' + fderiv ℝ (fun v => F (a r, v)) (b r) b') r := by
  have h1 : HasFDerivAt (fun q => F (q, b r))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inl ℝ A B)) (a r) :=
    HasFDerivAt.comp (g := F) (a r) hF.hasFDerivAt (hasFDerivAt_prodMk_left (a r) (b r))
  have h2 : HasFDerivAt (fun v => F (a r, v))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inr ℝ A B)) (b r) :=
    HasFDerivAt.comp (g := F) (b r) hF.hasFDerivAt (hasFDerivAt_prodMk_right (a r) (b r))
  have h := hF.hasFDerivAt.comp_hasDerivAt r (ha.prodMk hb)
  refine h.congr_deriv ?_
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-- The line through `p` along `v` has the derivative `v`. -/
private theorem hasDerivAt_line_res {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_res {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-! ### The change of basis along the network -/

omit [DecidableEq T] in
/-- **The hidden states move with the change of basis:** if the input `u` moves along `u Y`,
`Y ∈ 𝔤`, and the weights of every layer undo the change of basis `Y` of its input to first order,
every hidden state `h_ℓ` moves along `h_ℓ Y`. -/
private theorem hasDerivAt_residualHidden_res (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {u : ℝ → Matrix T d ℝ}
    (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0) (hu : HasDerivAt u (u 0 * Y) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y) = (κ ℓ).out (w 0 ℓ) v * Y) (ℓ : Fin (L + 1)) :
    HasDerivAt (fun s => residualHidden (lyr κ (w s)) χ.map (u s) ℓ)
      (residualHidden (lyr κ (w 0)) χ.map (u 0) ℓ * Y) 0 := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    simp only [residualHidden_succ]
    -- the input `v = χ(h)` of the layer moves along `v Y`
    have hv : HasDerivAt
        (fun s => (χ ℓ.castSucc).map (residualHidden (lyr κ (w s)) χ.map (u s) ℓ.castSucc))
        ((χ ℓ.castSucc).map (residualHidden (lyr κ (w 0)) χ.map (u 0) ℓ.castSucc) * Y) 0 := by
      have h1 := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ ℓ.castSucc)) _
        (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ih
      exact h1.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ ℓ.castSucc) _
        ((χ.lie_get d _).symm ▸ hY))
    -- so its output `o` moves along `o Y`
    have ho := hasDerivAt_comp_prod_res ((hκ ℓ) _ (Set.mem_univ _)).differentiableAt (hw ℓ) hv
    rw [Matrix.add_mul]
    exact ih.add (ho.congr_deriv (hstep ℓ _))

omit [DecidableEq T] in
/-- **The directions of the symmetries are flat:** the direction of the change of basis `Y ∈ 𝔤`,
with `Ė = E Y`, `Ḋ = -Y D` and weights of the layers that undo it to first order. For `Y = 0` it is
a direction of the symmetries inside the layers. -/
private theorem fderiv_residualFam_eq_zero_res (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ η : NetParams d dIn dOut (LayerWts κ))
    {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d) (hE : η.1 = θ.1 * Y) (hD : η.2.2 = -(Y * θ.2.2))
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (η.2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * Y) = (κ ℓ).out (θ.2.1 ℓ) v * Y)
    (x : Matrix T dIn ℝ) : fderiv ℝ (fun θ => residualFam κ χ θ x) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ : ∃ γ : ℝ → NetParams d dIn dOut (LayerWts κ), γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1 ℓ) (η.2.1 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line_res θ η,
      hasDerivAt_line_res θ.1 η.1, fun ℓ => hasDerivAt_line_res (θ.2.1 ℓ) (η.2.1 ℓ),
      hasDerivAt_line_res θ.2.2 η.2.2⟩
  -- the input `u = x E` moves along `u Y`
  have hu : HasDerivAt (fun s => x * (γ s).1) (x * (γ 0).1 * Y) 0 := by
    have h := hasDerivAt_matrix_mul_res (hasDerivAt_const (0 : ℝ) x) hγE
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hE, hγ0, Matrix.mul_assoc]
  -- so the last hidden state `h_L` moves along `h_L Y`, and `χ(h_L)` along `χ(h_L) Y`
  have hh := hasDerivAt_residualHidden_res κ hκ hχ hY hγw hu (by rw [hγ0]; exact hstep)
    (Fin.last L)
  have hv := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ (Fin.last L))) _
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  have hv' := hv.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ (Fin.last L)) _
    ((χ.lie_get d _).symm ▸ hY))
  -- the output does not move: `χ(h_L) Y D - χ(h_L) Y D = 0`
  have ho := (hasDerivAt_matrix_mul_res hv' hγD).congr_deriv (g' := 0) (by
    rw [hD, Function.comp_apply, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  have hF := ((analyticOnNhd_residualFam hκ hχ x) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  exact hF.unique ho

/-- The embedding, as a linear map of the parameters. -/
private noncomputable def netE_res (κ : Fin L → LayerSpec T d) :
    NetParams d dIn dOut (LayerWts κ) →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq T] in
private theorem netE_surjective_res (κ : Fin L → LayerSpec T d) :
    Function.Surjective (netE_res (dIn := dIn) (dOut := dOut) κ) :=
  fun E => ⟨(E, 0, 0), rfl⟩

/-- The weights of the layer `ℓ`, as a linear map of the parameters. -/
private noncomputable def netWt_res (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ) →L[ℝ] (κ ℓ).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq T] in
private theorem netWt_surjective_res (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    Function.Surjective (netWt_res (dIn := dIn) (dOut := dOut) κ ℓ) := by
  classical
  exact fun q => ⟨(0, Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q, 0),
    Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q⟩

omit [DecidableEq T] in
/-- **Theorem 2, the upper bound:** "The change of basis (2), the maps of Proposition 1 and the
symmetries inside the other layers preserve the function, so their directions are flat. For almost
all weights they are independent." -/
theorem ae_funDimOf_residualFam_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (χ : HiddenNorm L) (hχ : χ.Pos) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  classical
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- for almost all weights `E` has rank `d` and every layer has its space of flat directions
  have hgE : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      θ.1.rank = Fintype.card d :=
    (generically_rank_eq_card hIn).comp_linearMap (netE_res κ) (netE_surjective_res κ)
  have hgw : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      ∀ ℓ, ∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hsym ℓ).generic_flat.comp_linearMap (netWt_res κ ℓ)
      (netWt_surjective_res κ ℓ)
  filter_upwards [(hgE.and hgw).ae μ] with θ hθ
  obtain ⟨hE, hV⟩ := hθ
  choose V hVdim hVflat using hV
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1 ℓ)
  -- the directions `(E Y, (ρ_ℓ Y + v_ℓ)_ℓ, -Y D)` with `Y ∈ 𝔤` and `v_ℓ ∈ V_ℓ`
  let Φ : ((χ.lie d) × ∀ ℓ, V ℓ) →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ) :=
    { toFun := fun p => (θ.1 * (p.1 : Matrix d d ℝ),
        fun ℓ => ρ ℓ (p.1 : Matrix d d ℝ) + (p.2 ℓ : (κ ℓ).Wt), -((p.1 : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · exact (congrArg (· + _) (map_add (ρ ℓ) _ _)).trans (add_add_add_comm _ _ _ _)
        · exact (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
      map_smul' := fun c p => by
        refine Prod.ext (Matrix.mul_smul _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · exact (congrArg (· + _) (map_smul (ρ ℓ) c _)).trans (smul_add _ _ _).symm
        · exact (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm }
  -- "For almost all weights they are independent": `E Y` determines `Y`, as `E` has rank `d`
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * (p.1 : Matrix d d ℝ) = 0 :=
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.1) e
    have hY : (p.1 : Matrix d d ℝ) = 0 := by
      rw [← Matrix.one_mul (p.1 : Matrix d d ℝ), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
    have e2 : ∀ ℓ, ρ ℓ (p.1 : Matrix d d ℝ) + (p.2 ℓ : (κ ℓ).Wt) = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.2.1 ℓ) e
    refine Prod.ext (Subtype.ext hY) (funext fun ℓ => Subtype.ext ?_)
    have h := e2 ℓ
    rw [hY, map_zero, zero_add] at h
    exact h
  -- "The change of basis (2), the maps of Proposition 1 and the symmetries inside the other layers
  -- preserve the function, so their directions are flat"
  have hflat : ∀ η ∈ LinearMap.range Φ, ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (fun θ' => residualFam κ χ θ' x) θ η = 0 := by
    rintro _ ⟨p, rfl⟩ x
    refine fderiv_residualFam_eq_zero_res κ hκ hχ θ (Φ p) p.1.2 rfl rfl (fun ℓ v => ?_) x
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ)
      (ρ ℓ (p.1 : Matrix d d ℝ) + (p.2 ℓ : (κ ℓ).Wt)) + _ = _
    rw [map_add, hVflat ℓ _ (p.2 ℓ).2 v, add_zero]
    exact hρ ℓ _ v
  -- the count of the directions
  have hdim : χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, HiddenNorm.finrank_lie,
      Module.finrank_pi_fintype]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hVdim ℓ) _
  have h := funDimOf_add_finrank_le (residualFam κ χ) θ (fun x =>
    (analyticOnNhd_residualFam hκ hχ x θ (Set.mem_univ _)).differentiableAt) _ hflat
  omega

/-! ### The lower bound -/

/-- A direction of the residual network as one of the dense network, with `Ċ = 0`. -/
private noncomputable def toDenseDir_res (κ : Fin L → LayerSpec T d) :
    NetParams d dIn dOut (LayerWts κ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) where
  toFun η := (η.1, (η.2.1, 0), η.2.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (add_zero (0 : ConnIdx L → ℝ)).symm) rfl)
  map_smul' c _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (smul_zero c).symm) rfl)

omit [DecidableEq T] in
/-- The derivative of the residual network is that of the dense network at `C = (1, …, 1)` along the
directions with `Ċ = 0`. -/
private theorem fderiv_residualFam_eq_res (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ₀ η : NetParams d dIn dOut (LayerWts κ))
    (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => residualFam κ χ θ x) θ₀ η
      = fderiv ℝ (fun θ => denseFam κ χ θ x) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (toDenseDir_res κ η) := by
  -- along the line through `θ₀`, the residual network is the dense network on the line through
  -- `(θ₀, 1)` along `(η, 0)`
  have h1 := ((analyticOnNhd_residualFam hκ hχ x) θ₀
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_res θ₀ η) (by rw [zero_smul, add_zero])
  have h2 : ∀ p : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)),
      HasDerivAt (fun s : ℝ => denseFam κ χ (p + s • toDenseDir_res κ η) x)
        (fderiv ℝ (fun θ => denseFam κ χ θ x) p (toDenseDir_res κ η)) 0 := fun p =>
    ((analyticOnNhd_denseFam hκ hχ x) p
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hasDerivAt_line_res p _) (by rw [zero_smul, add_zero])
  refine h1.unique ((h2 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  refine (denseFam_one κ χ (θ₀ + s • η) x).symm.trans
    (congrArg (fun θ => denseFam κ χ θ x) (Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)))
  -- the connections stay at `1 + s 0 = 1`
  exact ((congrArg (1 + ·) (smul_zero s)).trans (add_zero (1 : ConnIdx L → ℝ))).symm

omit [DecidableEq T] in
/-- The flat directions of the residual network are flat directions of the dense network at
`C = (1, …, 1)` with `Ċ = 0`. -/
private theorem finrank_flatOf_residualFam_le_res (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ₀ : NetParams d dIn dOut (LayerWts κ)) :
    Module.finrank ℝ (flatOf (residualFam κ χ) θ₀)
      ≤ Module.finrank ℝ (flatOf (denseFam κ χ) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
        ⊓ (connDirs χ).comap (connProj κ) : Submodule ℝ _) := by
  have hinj : Function.Injective (toDenseDir_res (dIn := dIn) (dOut := dOut) κ) := by
    intro η η' h
    have h1 := congrArg (fun ζ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) =>
      ((ζ.1, ζ.2.1.1, ζ.2.2) : NetParams d dIn dOut (LayerWts κ))) h
    exact h1
  refine (Submodule.equivMapOfInjective _ hinj _).finrank_eq.trans_le
    (Submodule.finrank_mono ?_)
  rintro _ ⟨η, hη, rfl⟩
  refine ⟨mem_flatOf.2 fun x => ?_, (connDirs χ).zero_mem⟩
  rw [← fderiv_residualFam_eq_res κ hκ hχ]
  exact mem_flatOf.1 hη x

/-- **Theorem 2 for abstract layers:** at almost all weights the functional dimension of the
residual network is the number of parameters minus `d²` (`d (d - 1)/2` under pre-RMSNorm) minus the
layer symmetries. -/
theorem ae_funDimOf_residualFam (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (χ : HiddenNorm L) (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- weights `θ₀` at which the flat directions form a space of dimension at most
  -- `dim 𝔤 + layer symmetries`
  obtain ⟨θ₀, hθ₀⟩ := exists_finrank_flatOf_connDirs_le κ sym hχ hd hIn hOut hsym t hfree
  have h0 := (finrank_flatOf_residualFam_le_res κ hκ hχ θ₀).trans hθ₀
  have h1 := funDimOf_add_finrank_flatOf (residualFam κ χ) θ₀ fun x =>
    (analyticOnNhd_residualFam hκ hχ x θ₀ (Set.mem_univ _)).differentiableAt
  -- "As the outputs are analytic in the weights, the same bound then holds for almost all weights"
  filter_upwards [ae_funDimOf_residualFam_le κ sym χ hχ hIn hsym μ,
    ae_funDimOf_ge μ (residualFam κ χ) (analyticOnNhd_residualFam hκ hχ) θ₀] with θ h2 h3
  omega

end HyperLatent
