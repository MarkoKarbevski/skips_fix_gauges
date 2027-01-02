import LinearHybrid.Networks.Skipless
import LinearHybrid.Words.Network
import Batteries.Tactic.OpenPrivate

/-!
# One-hot inputs: the upper bound without skips

On one-hot inputs the network sees the table `E` only through the normalized rows `χ(E_v)`. Without
skips, every motion `χ(E_v) Y_0` of these rows, with any `Y_0 ∈ ℝ^{d×d}`, can be undone by the first
layer. So the first hidden state has a change of basis with `d²` numbers, also under pre-RMSNorm,
where real inputs allow only the `d (d - 1)/2` of an orthogonal one.

* `exists_tableMotion`: the motion of the table that moves every normalized row along `χ(E_v) Y_0`.
* `ae_funDimWords_skiplessFam_le`: at almost all weights the functional dimension on one-hot inputs
  is at most `Params - d² - L dim 𝔤 - ∑ sym ℓ`.
-/

namespace MoE

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

open private analyticOnNhd_skiplessHidden hasDerivAt_comp_prod_skl hasDerivAt_line_skl
  hasDerivAt_matrix_mul_skl fderiv_out_write netE_skl netWt_skl netWt_surjective_skl
  from LinearHybrid.Networks.Skipless

variable {T d V dOut : Type} [Fintype T] [Fintype d] [Fintype V] [Fintype dOut] {L : ℕ}

omit [Fintype V] in
/-- The normalization acts on every row by itself, so it commutes with a choice of rows. -/
theorem normMap_submatrix {S : Type} (ν : Normalization) (M : Matrix V d ℝ) (c : S → V) :
    (ν.map (M.submatrix c id) : Matrix S d ℝ) = (ν.map M).submatrix c id := by
  cases ν <;> rfl

/-- A choice of rows, as a continuous linear map. -/
noncomputable def chooseRows {S : Type} [Fintype S] (d : Type) [Fintype d] (c : S → V) :
    Matrix V d ℝ →L[ℝ] Matrix S d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.submatrix c id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **The motion of the table that moves every normalized row along `χ(E_v) Y`.** -/
theorem exists_tableMotion {ν : Normalization} (hν : ν.Pos) (E : Matrix V d ℝ) :
    ∃ τ : Matrix d d ℝ →ₗ[ℝ] Matrix V d ℝ, ∀ Y,
      fderiv ℝ (ν.map : Matrix V d ℝ → Matrix V d ℝ) E (τ Y) = ν.map E * Y := by
  classical
  have hinj : Function.Injective (fderiv ℝ (ν.map : Matrix V d ℝ → Matrix V d ℝ) E) := by
    cases ν with
    | none =>
      have e : fderiv ℝ (fun h : Matrix V d ℝ => h) E = ContinuousLinearMap.id ℝ _ := fderiv_fun_id
      intro k k' hk
      exact ((DFunLike.congr_fun e k).symm.trans hk).trans (DFunLike.congr_fun e k')
    | rms ε => exact Skips.injective_fderiv_rmsNorm hν E
  let D := LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (ν.map : Matrix V d ℝ → Matrix V d ℝ) E).toLinearMap hinj
  let m : Matrix d d ℝ →ₗ[ℝ] Matrix V d ℝ :=
    { toFun := fun Y => ν.map E * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  exact ⟨D.symm.toLinearMap ∘ₗ m, fun Y => D.apply_symm_apply (m Y)⟩

/-- The input matrix of a sequence of words chooses the rows of the table. -/
theorem oneHot_mul [DecidableEq V] {S n : Type} (c : S → V) (M : Matrix V n ℝ) :
    Skips.oneHot c * M = M.submatrix c id := by
  ext t k
  simp [Skips.oneHot, Matrix.mul_apply]

/-- **The hidden states move with changes of basis of their own,** after the normalization: if the
normalized input moves along `χ(u) Y_0` and every layer turns `Y_{ℓ-1}` into `Y_ℓ` to first order,
with `Y_ℓ ∈ 𝔤` for `ℓ ≥ 1`, then every normalized hidden state moves along `χ(h_ℓ) Y_ℓ`. -/
theorem hasDerivAt_normalized (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {Y : Fin (L + 1) → Matrix d d ℝ}
    (hY : ∀ ℓ : Fin L, Y ℓ.succ ∈ χ.lie d)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {u : ℝ → Matrix T d ℝ}
    (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    (hu : HasDerivAt (fun s => (χ 0).map (u s)) ((χ 0).map (u 0) * Y 0) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y ℓ.castSucc) = (κ ℓ).out (w 0 ℓ) v * Y ℓ.succ)
    (ℓ : Fin (L + 1)) :
    HasDerivAt (fun s => (χ ℓ).map (skiplessHidden (lyr κ (w s)) χ.map (u s) ℓ))
      ((χ ℓ).map (skiplessHidden (lyr κ (w 0)) χ.map (u 0) ℓ) * Y ℓ) 0 := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    -- the output `o` of the layer moves along `o Y`, and `χ(o)` along `χ(o) Y`
    have ho := hasDerivAt_comp_prod_skl ((hκ ℓ) _ (Set.mem_univ _)).differentiableAt (hw ℓ) ih
    have ho' := ho.congr_deriv (hstep ℓ _)
    have h1 := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ ℓ.succ)) _
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ho'
    exact h1.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ ℓ.succ) _
      ((χ.lie_get d _).symm ▸ hY _))

/-- **The directions of the symmetries are flat on words.** -/
theorem fderiv_onWords_eq_zero [DecidableEq T] [DecidableEq V] (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ η : NetParams d V dOut (LayerWts κ))
    {Y : Fin (L + 1) → Matrix d d ℝ} (hY : ∀ ℓ : Fin L, Y ℓ.succ ∈ χ.lie d)
    (hE : fderiv ℝ ((χ 0).map : Matrix V d ℝ → Matrix V d ℝ) θ.1 η.1 = (χ 0).map θ.1 * Y 0)
    (hD : η.2.2 = -(Y (Fin.last L) * θ.2.2))
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (η.2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * Y ℓ.castSucc) = (κ ℓ).out (θ.2.1 ℓ) v * Y ℓ.succ) :
    fderiv ℝ (onWords (skiplessFam κ χ)) θ η = 0 := by
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ : ∃ γ : ℝ → NetParams d V dOut (LayerWts κ), γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1 ℓ) (η.2.1 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line_skl θ η,
      hasDerivAt_line_skl θ.1 η.1, fun ℓ => hasDerivAt_line_skl (θ.2.1 ℓ) (η.2.1 ℓ),
      hasDerivAt_line_skl θ.2.2 η.2.2⟩
  have hF : DifferentiableAt ℝ (onWords (skiplessFam (dOut := dOut) κ χ)) θ :=
    differentiableAt_pi.2 fun c =>
      (analyticOnNhd_skiplessFam hκ hχ (Skips.oneHot c) θ (Set.mem_univ _)).differentiableAt
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  refine h1.unique (hasDerivAt_pi.2 fun c => ?_)
  -- the normalized first hidden state moves along `χ(h_0) Y_0`
  have hu : HasDerivAt (fun s => (χ 0).map (Skips.oneHot c * (γ s).1))
      ((χ 0).map (Skips.oneHot c * (γ 0).1) * Y 0) 0 := by
    have h2 := ((Normalization.analyticOnNhd_map (T := V) (d := d) (hχ 0)) θ.1
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγE
        (congrArg Prod.fst hγ0).symm
    have h3 := (chooseRows d c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have e1 : (fun s => (χ 0).map (Skips.oneHot c * (γ s).1))
        = (chooseRows d c) ∘ ((χ 0).map : Matrix V d ℝ → Matrix V d ℝ) ∘ fun s => (γ s).1 :=
      funext fun s => by
        rw [oneHot_mul, normMap_submatrix]
        rfl
    rw [e1]
    refine h3.congr_deriv ((congrArg (chooseRows d c) hE).trans ?_)
    rw [oneHot_mul, normMap_submatrix, hγ0]
    rfl
  have hh := hasDerivAt_normalized κ hκ hχ hY hγw hu (by rw [hγ0]; exact hstep) (Fin.last L)
  have ho := (hasDerivAt_matrix_mul_skl hh hγD).congr_deriv (g' := 0) (by
    rw [hD, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  exact ho

omit [Fintype V] in
/-- A matrix that the normalized rows multiply to zero is multiplied to zero by the rows. -/
theorem mul_eq_zero_of_normMap_mul {ν : Normalization} (hν : ν.Pos) (E : Matrix V d ℝ)
    {n : Type} {Y : Matrix d n ℝ} (h : ν.map E * Y = 0) : E * Y = 0 := by
  cases ν with
  | none => exact h
  | rms ε =>
    ext v k
    have h1 : ((Real.sqrt ((E v ⬝ᵥ E v) / (Fintype.card d : ℝ) + ε))⁻¹ • E v) ᵥ* Y = 0 :=
      congrFun h v
    rw [Matrix.smul_vecMul] at h1
    have hs : 0 < (E v ⬝ᵥ E v) / (Fintype.card d : ℝ) + ε := by
      have h2 : 0 ≤ (E v ⬝ᵥ E v) / (Fintype.card d : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (E v j)) (Nat.cast_nonneg _)
      have h3 : 0 < ε := hν
      linarith
    exact congrFun ((smul_eq_zero.1 h1).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hs).ne')) k

/-- **The upper bound on words:** at almost all weights the directions of the symmetries are flat
and independent: `d²` at the first hidden state, `dim 𝔤` at every later one, and the symmetries
inside the layers. -/
theorem ae_funDimWords_skiplessFam_le [DecidableEq T] [DecidableEq V] [Nonempty T]
    (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card V)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimWords (skiplessFam κ χ) θ
        + (Fintype.card d ^ 2 + L * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  have hdd : DecidableEq d := Classical.decEq d
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- for almost all weights `E` has rank `d`, every layer has its space of flat directions, and no
  -- change of basis of the output of a layer is without effect
  have hgE : Generically fun θ : NetParams d V dOut (LayerWts κ) =>
      θ.1.rank = Fintype.card d :=
    (generically_rank_eq_card hIn).comp_linearMap (netE_skl κ) fun E => ⟨(E, 0, 0), rfl⟩
  have hgw : Generically fun θ : NetParams d V dOut (LayerWts κ) =>
      ∀ ℓ, ∃ U : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ U
        ∧ ∀ η ∈ U, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hsym ℓ).generic_flat.comp_linearMap (netWt_skl κ ℓ)
      (netWt_surjective_skl κ ℓ)
  have hgo : Generically fun θ : NetParams d V dOut (LayerWts κ) =>
      ∀ ℓ, ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out (θ.2.1 ℓ) v * Y = 0) → Y = 0 :=
    Generically.all fun ℓ => (generically_out_mul_eq_zero (hκ ℓ) (hch ℓ)).comp_linearMap
      (netWt_skl κ ℓ) (netWt_surjective_skl κ ℓ)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hU⟩, hO⟩ := hθ
  choose U hUdim hUflat using hU
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1 ℓ)
  obtain ⟨τ, hτ⟩ := exists_tableMotion (hχ 0) θ.1
  -- the directions with any `Y_0`, one `Y_ℓ ∈ 𝔤` for every later hidden state, and `σ_ℓ ∈ U_ℓ`
  let Dir := (Matrix d d ℝ × (Fin L → χ.lie d)) × ∀ ℓ, U ℓ
  let Ys : Fin (L + 1) → Dir →ₗ[ℝ] Matrix d d ℝ := Fin.cons
    ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)) fun ℓ => (χ.lie d).subtype.comp
      ((LinearMap.proj ℓ).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have hYlie : ∀ (p : Dir) (ℓ : Fin L), Ys ℓ.succ p ∈ χ.lie d := fun p ℓ => (p.1.2 ℓ).2
  let Wd : ∀ ℓ : Fin L, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt := fun ℓ =>
    { toFun := fun Z => (0, (θ.2.1 ℓ).2 * Z)
      map_add' := fun Z Z' => Prod.ext (add_zero 0).symm (Matrix.mul_add _ _ _)
      map_smul' := fun c Z => Prod.ext (smul_zero c).symm (Matrix.mul_smul _ _ _) }
  let Rd : Matrix d d ℝ →ₗ[ℝ] Matrix d dOut ℝ :=
    { toFun := fun Z => -(Z * θ.2.2)
      map_add' := fun Z Z' => (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
      map_smul' := fun c Z => (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm }
  let Φ : Dir →ₗ[ℝ] NetParams d V dOut (LayerWts κ) :=
    (τ.comp (Ys 0)).prod ((LinearMap.pi fun ℓ => (ρ ℓ).comp (Ys ℓ.castSucc)
      + (Wd ℓ).comp (Ys ℓ.succ - Ys ℓ.castSucc)
      + (U ℓ).subtype.comp ((LinearMap.proj ℓ).comp (LinearMap.snd ℝ _ _))).prod
        (Rd.comp (Ys (Fin.last L))))
  -- the motion of the layer `ℓ` along these directions
  have hmove : ∀ (p : Dir) ℓ v, fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) ((Φ p).2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * Ys ℓ.castSucc p)
        = (κ ℓ).out (θ.2.1 ℓ) v * Ys ℓ.succ p := by
    intro p ℓ v
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (ρ ℓ (Ys ℓ.castSucc p)
      + Wd ℓ (Ys ℓ.succ p - Ys ℓ.castSucc p) + (p.2 ℓ : (κ ℓ).Wt)) + _ = _
    have h1 := hρ ℓ (Ys ℓ.castSucc p) v
    have h2 : fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ)
        (Wd ℓ (Ys ℓ.succ p - Ys ℓ.castSucc p))
          = (κ ℓ).out (θ.2.1 ℓ) v * (Ys ℓ.succ p - Ys ℓ.castSucc p) :=
      fderiv_out_write (hκ ℓ) _ _ _
    rw [map_add, map_add, hUflat ℓ _ (p.2 ℓ).2 v, add_zero, h2, add_right_comm, h1,
      ← Matrix.mul_add, add_sub_cancel]
  -- they are independent
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d V ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : τ (Ys 0 p) = 0 := congrArg (fun η : NetParams d V dOut (LayerWts κ) => η.1) e
    have e2 : ∀ ℓ, (Φ p).2.1 ℓ = 0 := fun ℓ =>
      congrArg (fun η : NetParams d V dOut (LayerWts κ) => η.2.1 ℓ) e
    -- `Y_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, Ys ℓ p = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero =>
        have h1 : (χ 0).map θ.1 * Ys 0 p = 0 := by
          rw [← hτ, e1, map_zero]
        rw [← Matrix.one_mul (Ys 0 p), ← hEp, Matrix.mul_assoc,
          mul_eq_zero_of_normMap_mul (hχ 0) _ h1, Matrix.mul_zero]
      | succ ℓ ih =>
        refine hO ℓ _ fun v => ?_
        rw [← hmove p ℓ v, e2 ℓ, ih, Matrix.mul_zero, map_zero, map_zero, add_zero]
    refine Prod.ext (Prod.ext (hY 0) (funext fun ℓ => Subtype.ext (hY ℓ.succ)))
      (funext fun ℓ => Subtype.ext ?_)
    have h : ρ ℓ (Ys ℓ.castSucc p) + Wd ℓ (Ys ℓ.succ p - Ys ℓ.castSucc p)
      + (p.2 ℓ : (κ ℓ).Wt) = 0 := e2 ℓ
    rw [hY, hY, sub_zero, map_zero, map_zero, zero_add, zero_add] at h
    exact h
  -- they are flat
  have hflat : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (onWords (skiplessFam κ χ)) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    exact fderiv_onWords_eq_zero κ hκ hχ θ (Φ p) (Y := fun ℓ => Ys ℓ p) (hYlie p) (hτ _) rfl
      (hmove p)
  -- the count of the directions
  have hdim : Fintype.card d ^ 2 + L * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
      ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, HiddenNorm.finrank_lie, smul_eq_mul, Module.finrank_matrix,
      Module.finrank_self, mul_one, ← pow_two]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hUdim ℓ) _
  have h1 := Submodule.finrank_mono hflat
  have h2 := funDimWords_add_finrank_ker (skiplessFam (dOut := dOut) κ χ) θ
  omega

end MoE
