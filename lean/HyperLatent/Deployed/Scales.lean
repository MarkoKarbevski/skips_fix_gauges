import HyperLatent.Deployed.Kernel
import HyperLatent.Deployed.Ends
import HyperLatent.Manifold.Scales

/-!
# From free numbers to weights in mHC as deployed

Paper, Appendix D.2, proof of Theorem 14, the step "Free variables". As in
Theorem 5 (`HyperLatent/Manifold/Scales.lean`), the scales of the layers are chosen first, with the
gates as further variables, and then the scales of the gates; the gates `c` at the end, if there are
any, are one more group. The logits stay functions of the state, with matrices `φ̄^res` at which
the mixing sees all logits but the redundant ones.

* `exists_finrank_sumMove_le`: there are weights at which the directions among those that are left
  with `𝟏^⊤ Γ_L(u) = 0` for all `u` form a space of dimension at most the layer symmetries.
* `exists_finrank_endMove_le`: the same for `Λ(u) = 0` with gates at the end, where these gates
  are `σ(r_i û f)` with different `r_i > 0`.

The steps: `𝟏^⊤ Γ_L` and `Λ` are analytic in the state and the numbers, and affine in the scales
(`IsAffine_dsc`), because only the change `ȯ_k` of the outputs contains the scale of the layer
`k`. The scales are chosen for all such families of maps at once (`exists_scales_dsc`). At the
scales `1` and at independent numbers the common kernel has at most the dimension of the layer
symmetries
(`finrank_ker_sumFree_dsc`, `finrank_ker_endFree_dsc`).
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

section Helpers

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ}

/-! ### The first-order quantities are analytic -/

section Analytic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : Fin L → LayerSpec T d}
  {D : Z → FirstOrder κ n} {u : Z → Matrix T d ℝ} {z₀ : Z} (h : AnalyticData_sca D u z₀)
  (M : MixMap n)
include h

/-- Helper: the mixing matrices `S(Ω_k)` are analytic. -/
private theorem analyticAt_mix_dsc (k : Fin L) (t : T) (i m : Fin n) :
    AnalyticAt ℝ (fun z => M.S ((D z).Ω k t) i m) z₀ :=
  analyticAt_entry_sca ((M.analytic _ (Set.mem_univ _)).comp_of_eq
    (analyticAt_matrix_sca (h.Ω k t)) rfl) i m

/-- Helper: `Δ_ℓ` is analytic. -/
private theorem analyticAt_state_dsc (ℓ : Fin (L + 1)) :
    ∀ i t j, AnalyticAt ℝ (fun z => (D z).state M.S ℓ i t j) z₀ := by
  induction ℓ using Fin.induction with
  | zero => exact fun i t j => analyticAt_const
  | succ k ih =>
    intro i t j
    have h1 : AnalyticAt ℝ (fun z => ∑ m, M.S ((D z).Ω k t) i m
        * (D z).state M.S k.castSucc m t j + (D z).b k t i * (D z).o k t j) z₀ :=
      (Finset.analyticAt_fun_sum _ fun m _ =>
        (analyticAt_mix_dsc h M k t i m).fun_mul (ih m t j)).fun_add
        ((h.b k t i).fun_mul (h.o k t j))
    exact h1

variable {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (ζ : Fin L → GateIn n d)
include hεg

/-- Helper: `Ȧ_k` is analytic. -/
private theorem analyticAt_mixMove_dsc (k : Fin L) (t : T) (i m : Fin n) :
    AnalyticAt ℝ (fun z => (D z).mixMove M.S εg (u z) ζ k t i m) z₀ := by
  have h1 : ∀ r m, AnalyticAt ℝ (fun z => (Matrix.of fun r m => FirstOrder.gateDir (εg k) (u z)
      ((D z).state M.S k.castSucc) (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m) :
      Matrix (Fin n) (Fin n) ℝ) r m) z₀ := fun r m =>
    analyticAt_gateDir_sca (hεg k) h.u (analyticAt_state_dsc h M k.castSucc) (ζ k).2.2.1
      (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m)
  exact analyticAt_entry_sca (analyticAt_fderiv_sca M.analytic
    (analyticAt_matrix_sca (h.Ω k t)) (analyticAt_matrix_sca h1)) i m

/-- Helper: the change `ȧ_k` is analytic. -/
private theorem analyticAt_readMove_dsc (k : Fin L) (t : T) (i : Fin n) :
    AnalyticAt ℝ (fun z => (D z).readMove M.S εg (u z) ζ k t i) z₀ :=
  ((h.a k t i).fun_mul (analyticAt_const.fun_sub (h.a k t i))).fun_mul
    (analyticAt_gateDir_sca (hεg k) h.u (analyticAt_state_dsc h M _) _ _ t i)

/-- Helper: the change `ḃ_k` is analytic. -/
private theorem analyticAt_writeMove_dsc (k : Fin L) (t : T) (i : Fin n) :
    AnalyticAt ℝ (fun z => (D z).writeMove M.S εg (u z) ζ k t i) z₀ :=
  ((h.b k t i).fun_mul (analyticAt_const.fun_sub (h.b k t i).div_const)).fun_mul
    (analyticAt_gateDir_sca (hεg k) h.u (analyticAt_state_dsc h M _) _ _ t i)

omit ζ in
/-- Helper: the change `ȯ_k` of the output of a layer is analytic. -/
private theorem analyticAt_outMove_dsc {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (k : Fin L) (t : T) (j : d) :
    AnalyticAt ℝ (fun z => (D z).outMove M.S (.rms ε) εg (u z) η k t j) z₀ := by
  have h0 : AnalyticAt ℝ (fun z => scaleRows
      (fun t => ∑ i, (D z).readMove M.S εg (u z) η.2 k t i) (u z)) z₀ := by
    refine analyticAt_matrix_sca fun t j => ?_
    have h1 : AnalyticAt ℝ (fun z => (∑ i, (D z).readMove M.S εg (u z) η.2 k t i) * u z t j) z₀ :=
      (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_readMove_dsc h M hεg η.2 k t i).fun_mul
        (h.u t j)
    exact h1
  have h1 : AnalyticAt ℝ (fun z => fderiv ℝ
      (Skips.rmsNorm (ε k.castSucc) : Matrix T d ℝ → Matrix T d ℝ)
      (scaleRows (fun t => ∑ i, (D z).a k t i) (u z))
      (scaleRows (fun t => ∑ i, (D z).readMove M.S εg (u z) η.2 k t i) (u z))) z₀ :=
    analyticAt_fderiv_sca (Skips.analyticOnNhd_rmsNorm (hε k.castSucc)) (h.scaled k) h0
  exact analyticAt_entry_sca ((h.P k (η.1 k)).fun_add (analyticAt_apply_sca (h.V k) h1)) t j

omit ζ in
/-- Helper: `Γ_ℓ` is analytic. -/
private theorem analyticAt_stateMove_dsc {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (ℓ : Fin (L + 1)) :
    ∀ i t j, AnalyticAt ℝ (fun z => (D z).stateMove M.S (.rms ε) εg (u z) η ℓ i t j) z₀ := by
  induction ℓ using Fin.induction with
  | zero => exact fun i t j => analyticAt_const
  | succ k ih =>
    intro i t j
    have h1 : AnalyticAt ℝ (fun z => ∑ m, M.S ((D z).Ω k t) i m
        * (D z).stateMove M.S (.rms ε) εg (u z) η k.castSucc m t j) z₀ :=
      Finset.analyticAt_fun_sum _ fun m _ => (analyticAt_mix_dsc h M k t i m).fun_mul (ih m t j)
    have h2 : AnalyticAt ℝ (fun z => ∑ m, (D z).mixMove M.S εg (u z) η.2 k t i m
        * (D z).state M.S k.castSucc m t j) z₀ :=
      Finset.analyticAt_fun_sum _ fun m _ =>
        (analyticAt_mixMove_dsc h M hεg η.2 k t i m).fun_mul (analyticAt_state_dsc h M _ m t j)
    have h3 := (h.b k t i).fun_mul (analyticAt_outMove_dsc h M hεg hε η k t j)
    have h4 := (analyticAt_writeMove_dsc h M hεg η.2 k t i).fun_mul (h.o k t j)
    have h5 := ((h1.fun_add h2).fun_add h3).fun_add h4
    simp only [FirstOrder.stateMove_succ, Matrix.of_apply]
    exact h5

omit ζ in
/-- Helper: `𝟏^⊤ Γ_L` is analytic. -/
private theorem analyticAt_sumMove_dsc {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    AnalyticAt ℝ (fun z => (D z).sumMove M.S (.rms ε) εg (u z) η) z₀ := by
  simp only [FirstOrder.sumMove_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_matrix_sca (analyticAt_stateMove_dsc h M hεg hε η _ i)

omit ζ in
/-- Helper: the part `Λ` of the change of `a_{L+1} h_L` is analytic. -/
private theorem analyticAt_endMove_dsc {ε : Fin (L + 1) → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεe : 0 < εe) (φ : Matrix d (Fin n) ℝ) {c : Z → T → Fin n → ℝ}
    (hc : ∀ t i, AnalyticAt ℝ (fun z => c z t i) z₀)
    (η : (LayerWts κ × (Fin L → GateIn n d)) × Matrix (Fin n × d) (Fin n) ℝ) :
    AnalyticAt ℝ (fun z => (D z).endMove M.S (.rms ε) εg εe φ (c z) (u z) η) z₀ := by
  refine analyticAt_matrix_sca fun t j => ?_
  have h1 : AnalyticAt ℝ (fun z => ∑ i, c z t i
      * (D z).stateMove M.S (.rms ε) εg (u z) η.1 (Fin.last L) i t j) z₀ :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      (hc t i).fun_mul (analyticAt_stateMove_dsc h M hεg hε η.1 _ i t j)
  have h2 : ∀ i, AnalyticAt ℝ (fun z => (stackRows ((D z).state M.S (Fin.last L)) * η.2) t i) z₀ :=
    fun i => analyticAt_mul_sca (f := fun z => stackRows ((D z).state M.S (Fin.last L)))
      (g := fun _ => η.2) (fun t p => analyticAt_state_dsc h M (Fin.last L) p.1 t p.2)
      (fun _ _ => analyticAt_const) t i
  have h3 : AnalyticAt ℝ (fun z => fderiv ℝ (Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) (u z)
      ((n : ℝ)⁻¹ • (D z).sumMove M.S (.rms ε) εg (u z) η.1)) z₀ :=
    analyticAt_fderiv_sca (Skips.analyticOnNhd_rmsNorm hεe) (analyticAt_matrix_sca h.u)
      ((analyticAt_sumMove_dsc h M hεg hε η.1).fun_const_smul (c := (n : ℝ)⁻¹))
  have h4 := fun i => analyticAt_mul_sca (g := fun _ => φ) (analyticAt_entry_sca h3)
    (fun _ _ => analyticAt_const) t i
  have h5 : AnalyticAt ℝ (fun z => (∑ i, c z t i * (1 - c z t i)
      * (rmsFactor εe (u z) t * (stackRows ((D z).state M.S (Fin.last L)) * η.2) t i
        + (fderiv ℝ (Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) (u z)
          ((n : ℝ)⁻¹ • (D z).sumMove M.S (.rms ε) εg (u z) η.1) * φ) t i)) * u z t j) z₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ =>
      ((hc t i).fun_mul (analyticAt_const.fun_sub (hc t i))).fun_mul
        (((analyticAt_rmsFactor_sca hεe h.u t).fun_mul (h2 i)).fun_add (h4 i))).fun_mul (h.u t j)
  exact h1.fun_add h5

end Analytic

/-! ### The changes are affine in the scales of the layers -/

section Affine

/-- Helper: a function of the scales of the layers that is a constant plus a linear map. -/
private def IsAffine_dsc {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (Fin L → ℝ) → E) : Prop :=
  ∃ (c : E) (A : (Fin L → ℝ) →ₗ[ℝ] E), ∀ lam, f lam = c + A lam

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- Helper: constants are affine. -/
private theorem IsAffine_dsc.const (c : E) : IsAffine_dsc fun _ : Fin L → ℝ => c :=
  ⟨c, 0, fun _ => (add_zero c).symm⟩

/-- Helper: a constant plus a scale times a constant is affine. -/
private theorem IsAffine_dsc.scale (k : Fin L) (c c' : E) :
    IsAffine_dsc fun lam : Fin L → ℝ => c + lam k • c' :=
  ⟨c, (LinearMap.proj k : (Fin L → ℝ) →ₗ[ℝ] ℝ).smulRight c', fun _ => rfl⟩

/-- Helper: sums of affine functions are affine. -/
private theorem IsAffine_dsc.add {f g : (Fin L → ℝ) → E} (hf : IsAffine_dsc f)
    (hg : IsAffine_dsc g) : IsAffine_dsc fun lam => f lam + g lam := by
  obtain ⟨c, A, h⟩ := hf
  obtain ⟨c', A', h'⟩ := hg
  exact ⟨c + c', A + A', fun lam => by
    show f lam + g lam = _
    rw [h, h', LinearMap.add_apply]
    abel⟩

/-- Helper: linear maps of affine functions are affine. -/
private theorem IsAffine_dsc.map {f : (Fin L → ℝ) → E} (hf : IsAffine_dsc f) (l : E →ₗ[ℝ] E') :
    IsAffine_dsc fun lam => l (f lam) := by
  obtain ⟨c, A, h⟩ := hf
  exact ⟨l c, l ∘ₗ A, fun lam => by
    show l (f lam) = _
    rw [h, map_add, LinearMap.comp_apply]⟩

/-- Helper: an affine function through its values at `0` and at the unit scales. -/
private theorem IsAffine_dsc.eq {f : (Fin L → ℝ) → E} (hf : IsAffine_dsc f) (lam : Fin L → ℝ) :
    f lam = f 0 + ∑ k, lam k • (f (Pi.single k 1) - f 0) := by
  classical
  obtain ⟨c, A, h⟩ := hf
  have h1 : ∀ k, f (Pi.single k 1) - f 0 = A (Pi.single k 1) := fun k => by
    rw [h, h, map_zero, add_zero, add_sub_cancel_left]
  simp only [h1]
  rw [h, h 0, map_zero, add_zero]
  conv_lhs => rw [← Finset.univ_sum_single lam]
  rw [map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ}
  {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (M : MixMap n)
  (χ : HiddenNorm L) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
  (u : Matrix T d ℝ) (y : FreeNums F n)

/-- Helper: **`Γ_ℓ` is affine in the scales:** only `ȯ_k` contains the scale `λ_k`, in the factors
`P₀ + λ_k P₁` and `V₀ + λ_k V₁`. -/
private theorem isAffine_stateMove_dsc (η : LayerWts κ × (Fin L → GateIn n d)) (ℓ : Fin (L + 1)) :
    IsAffine_dsc fun lam => (freeData F χ εg φ lam u y).stateMove M.S χ εg u η ℓ := by
  induction ℓ using Fin.induction with
  | zero => exact .const 0
  | succ k ih =>
    -- `ȯ_k` is affine
    have h1 : IsAffine_dsc fun lam => (freeData F χ εg φ lam u y).outMove M.S χ εg u η k := by
      obtain ⟨p, hp⟩ : ∃ p, p = fderiv ℝ (χ k.castSucc).map
          (scaleRows (fun t => ∑ i, (y k).1.1 t i) u) (scaleRows (fun t =>
            ∑ i, (freeData F χ εg φ 0 u y).readMove M.S εg u η.2 k t i) u) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2) := ⟨_, rfl⟩
      have h2 : ∀ lam, (freeData F χ εg φ lam u y).outMove M.S χ εg u η k
          = ((F k).P₀ v (η.1 k) + lam k • (F k).P₁ v (η.1 k))
            + ((F k).V₀ v p + lam k • (F k).V₁ v p) := by
        intro lam
        rw [hp, hv]
        rfl
      simp only [h2]
      exact (IsAffine_dsc.scale k _ _).add (.scale k _ _)
    -- the linear maps `Γ ↦ A_k Γ` and `ȯ ↦ b_k ȯ`
    let l₁ : (Fin n → Matrix T d ℝ) →ₗ[ℝ] Fin n → Matrix T d ℝ :=
      { toFun := fun Γ i => Matrix.of fun t j => ∑ m, M.S (mixLogits (εg k) (φ k) u t) i m * Γ m t j
        map_add' := fun Γ Γ' => by
          funext i
          ext t j
          simp only [Pi.add_apply, Matrix.add_apply, of_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r Γ => by
          funext i
          ext t j
          simp only [Pi.smul_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Finset.mul_sum,
            mul_left_comm r, RingHom.id_apply] }
    let l₂ : Matrix T d ℝ →ₗ[ℝ] Fin n → Matrix T d ℝ :=
      { toFun := fun p i => Matrix.of fun t j => (y k).1.2 t i * p t j
        map_add' := fun p p' => by
          funext i
          ext t j
          exact mul_add _ _ _
        map_smul' := fun r p => by
          funext i
          ext t j
          exact mul_left_comm _ _ _ }
    -- the other terms contain no scales
    let c : Fin n → Matrix T d ℝ := fun i => Matrix.of fun t j =>
      ∑ m, (freeData F χ εg φ 0 u y).mixMove M.S εg u η.2 k t i m
          * (freeData F χ εg φ 0 u y).state M.S k.castSucc m t j
        + (freeData F χ εg φ 0 u y).writeMove M.S εg u η.2 k t i
          * (freeData F χ εg φ 0 u y).o k t j
    have h3 : ∀ lam, (freeData F χ εg φ lam u y).stateMove M.S χ εg u η k.succ
        = l₁ ((freeData F χ εg φ lam u y).stateMove M.S χ εg u η k.castSucc)
          + l₂ ((freeData F χ εg φ lam u y).outMove M.S χ εg u η k) + c := by
      intro lam
      rw [FirstOrder.stateMove_succ]
      funext i
      ext t j
      show ∑ m, M.S (mixLogits (εg k) (φ k) u t) i m
            * (freeData F χ εg φ lam u y).stateMove M.S χ εg u η k.castSucc m t j
          + ∑ m, (freeData F χ εg φ 0 u y).mixMove M.S εg u η.2 k t i m
            * (freeData F χ εg φ 0 u y).state M.S k.castSucc m t j
          + (y k).1.2 t i * (freeData F χ εg φ lam u y).outMove M.S χ εg u η k t j
          + (freeData F χ εg φ 0 u y).writeMove M.S εg u η.2 k t i
            * (freeData F χ εg φ 0 u y).o k t j
        = ∑ m, M.S (mixLogits (εg k) (φ k) u t) i m
            * (freeData F χ εg φ lam u y).stateMove M.S χ εg u η k.castSucc m t j
          + (y k).1.2 t i * (freeData F χ εg φ lam u y).outMove M.S χ εg u η k t j
          + (∑ m, (freeData F χ εg φ 0 u y).mixMove M.S εg u η.2 k t i m
              * (freeData F χ εg φ 0 u y).state M.S k.castSucc m t j
            + (freeData F χ εg φ 0 u y).writeMove M.S εg u η.2 k t i
              * (freeData F χ εg φ 0 u y).o k t j)
      ring
    simp only [h3]
    exact ((ih.map l₁).add (h1.map l₂)).add (.const c)

/-- Helper: the sum `𝟏^⊤ Γ_L` is affine in the scales. -/
private theorem isAffine_sumMove_dsc (η : LayerWts κ × (Fin L → GateIn n d)) :
    IsAffine_dsc fun lam => (freeData F χ εg φ lam u y).sumMove M.S χ εg u η :=
  (isAffine_stateMove_dsc F M χ εg φ u y η (Fin.last L)).map
    (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Matrix T d ℝ) i)

/-- Helper: the part `Λ` of the change of `a_{L+1} h_L` is affine in the scales. -/
private theorem isAffine_endMove_dsc (εe : ℝ) (φe : Matrix d (Fin n) ℝ) (c : T → Fin n → ℝ)
    (η : (LayerWts κ × (Fin L → GateIn n d)) × Matrix (Fin n × d) (Fin n) ℝ) :
    IsAffine_dsc fun lam => (freeData F χ εg φ lam u y).endMove M.S χ εg εe φe c u η := by
  -- `Λ` is a linear map of `Γ_L` plus a term without scales
  let s : (Fin n → Matrix T d ℝ) →ₗ[ℝ] Matrix T d ℝ :=
    ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Matrix T d ℝ) i
  let D : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
    (fderiv ℝ (Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) u).toLinearMap
  let l : (Fin n → Matrix T d ℝ) →ₗ[ℝ] Matrix T d ℝ :=
    { toFun := fun Γ => Matrix.of fun t j => ∑ i, c t i * Γ i t j
        + (∑ i, c t i * (1 - c t i) * (D ((n : ℝ)⁻¹ • s Γ) * φe) t i) * u t j
      map_add' := fun Γ Γ' => by
        ext t j
        simp only [map_add, smul_add, Matrix.add_mul, Pi.add_apply, Matrix.add_apply, of_apply,
          mul_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r Γ => by
        ext t j
        simp only [map_smul, smul_comm _ r, Matrix.smul_mul, Pi.smul_apply, Matrix.smul_apply,
          of_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, ← mul_assoc r, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
          (congrArg (· * u t j) (Finset.sum_congr rfl fun i _ => by ring)) }
  let c₀ : Matrix T d ℝ := Matrix.of fun t j => (∑ i, c t i * (1 - c t i)
    * (rmsFactor εe u t
      * (stackRows ((freeData F χ εg φ 0 u y).state M.S (Fin.last L)) * η.2) t i)) * u t j
  have h1 : ∀ lam, (freeData F χ εg φ lam u y).endMove M.S χ εg εe φe c u η
      = l ((freeData F χ εg φ lam u y).stateMove M.S χ εg u η.1 (Fin.last L)) + c₀ := by
    intro lam
    ext t j
    show ∑ i, c t i * (freeData F χ εg φ lam u y).stateMove M.S χ εg u η.1 (Fin.last L) i t j
        + (∑ i, c t i * (1 - c t i) * (rmsFactor εe u t
            * (stackRows ((freeData F χ εg φ 0 u y).state M.S (Fin.last L)) * η.2) t i
          + (D ((n : ℝ)⁻¹ • s ((freeData F χ εg φ lam u y).stateMove M.S χ εg u η.1
              (Fin.last L))) * φe) t i)) * u t j
      = (∑ i, c t i * (freeData F χ εg φ lam u y).stateMove M.S χ εg u η.1 (Fin.last L) i t j
        + (∑ i, c t i * (1 - c t i) * (D ((n : ℝ)⁻¹ • s ((freeData F χ εg φ lam u y).stateMove
            M.S χ εg u η.1 (Fin.last L))) * φe) t i) * u t j)
        + (∑ i, c t i * (1 - c t i) * (rmsFactor εe u t
          * (stackRows ((freeData F χ εg φ 0 u y).state M.S (Fin.last L)) * η.2) t i)) * u t j
    simp only [mul_add, Finset.sum_add_distrib, add_mul]
    ring
  simp only [h1]
  exact ((isAffine_stateMove_dsc F M χ εg φ u y η.1 (Fin.last L)).map l).add (.const c₀)

end Affine

/-! ### The choice of the scales -/

/-- Helper: **the gates at the end are free numbers of the state** near the state with all rows
`e₀`: the numbers `c_i = σ(λ r_i û e₀^⊤)`, if the positive numbers `r_i` are linearly independent
over `ℚ`. -/
private theorem exists_open_endRow_dsc (hn : 1 ≤ n) {εe : ℝ} (hεe : 0 < εe) {e₀ : d → ℝ}
    (he₀ : e₀ ≠ 0) {r₀ : Fin n → ℝ} (hr₀ : ∀ i, 0 < r₀ i) (hli : LinearIndependent ℚ r₀) :
    ∃ B : Set (Matrix T d ℝ), IsOpen B ∧ (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ B ∧
      FreeOn B fun nu u => endRow εe (endPoint e₀ (nu • r₀)) u := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hee : 0 < e₀ ⬝ᵥ e₀ := (Finset.sum_nonneg fun i _ => mul_self_nonneg (e₀ i)).lt_of_ne'
    fun h => he₀ (dotProduct_self_eq_zero.1 h)
  obtain ⟨c, hc, hce⟩ := exists_rms_const_sca (T := T) hεe e₀ one_pos
  rw [one_smul] at hce
  have hδ : 0 < c * (e₀ ⬝ᵥ e₀) / 2 := half_pos (mul_pos hc hee)
  -- the states `v = N(u)` at which the sigmoids are free
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : Set (Matrix T d ℝ),
    N₀ = {x | ∀ t, c * (e₀ ⬝ᵥ e₀) / 2 < x t ⬝ᵥ e₀} := ⟨_, rfl⟩
  have hopen : IsOpen N₀ := hN₀ ▸ isOpen_reads_sca id e₀ _
  have hfree := freeOn_sigmoid_sca (T := T) hr₀ hli he₀ hδ
  rw [← hN₀] at hfree
  have hcont : Continuous (Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) :=
    continuousOn_univ.1 (Skips.analyticOnNhd_rmsNorm hεe).continuousOn
  have hB : IsOpen ((Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) ⁻¹' N₀) :=
    hopen.preimage hcont
  refine ⟨_, hB, ?_, ?_⟩
  · show Skips.rmsNorm εe (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ N₀
    rw [hce, hN₀]
    intro t
    show c * (e₀ ⬝ᵥ e₀) / 2 < (c • e₀) ⬝ᵥ e₀
    rw [smul_dotProduct]
    exact half_lt_self (mul_pos hc hee)
  · -- the factors `α = 1`, without further variables
    have hone : ∀ u : Matrix T d ℝ, scaleRows (fun _ => (1 : ℝ)) u = u := fun u =>
      funext fun t => one_smul ℝ (u t)
    have h1 := FreeOn.comp_rms_sca (Z := Unit) hεe hfree fun _ _ => (1 : ℝ)
    simp only [hone] at h1
    have h2 := hB.preimage (ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit).continuous
    have h3 : {p : Matrix T d ℝ × Unit | (∀ _ : T, (0 : ℝ) < 1) ∧ Skips.rmsNorm εe p.1 ∈ N₀}
        = ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit ⁻¹'
          ((Skips.rmsNorm εe : Matrix T d ℝ → Matrix T d ℝ) ⁻¹' N₀) :=
      Set.ext fun p => ⟨fun hp => hp.2, fun hp => ⟨fun _ => one_pos, hp⟩⟩
    rw [h3] at h1
    refine h1.map_sca h2 (ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit)
      (fun u hu => ⟨(u, 0), hu, rfl⟩) (ContinuousLinearMap.id ℝ _) (fun y => ⟨y, rfl⟩)
      fun nu x _ => funext fun t => funext fun i => congrArg Real.sigmoid ?_
    show nu * (r₀ i * (Skips.rmsNorm εe x.1 t ⬝ᵥ e₀))
      = (Skips.rmsNorm εe x.1 * endPoint e₀ (nu • r₀)) t i
    rw [Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = Skips.rmsNorm εe x.1 t j * (nu * r₀ i * e₀ j)
    ring

/-- Helper: the gates at the end are analytic in the state. -/
private theorem analyticAt_endRow_dsc {εe : ℝ} (hεe : 0 < εe) (φ : Matrix d (Fin n) ℝ)
    (u : Matrix T d ℝ) : AnalyticAt ℝ (fun u : Matrix T d ℝ => endRow εe φ u) u :=
  AnalyticAt.pi fun t => AnalyticAt.pi fun i =>
    (analyticAt_mul_sca (f := fun u : Matrix T d ℝ => Skips.rmsNorm εe u) (g := fun _ => φ)
      (analyticAt_rmsNorm_sca hεe (analyticAt_entry_sca analyticAt_id))
      (fun _ _ => analyticAt_const) t i).sigmoid'

/-- Helper: numbers that are free at the states in `B` are free when there are further
variables. -/
private theorem FreeOn.fst_dsc {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Set X}
    {wf : ℝ → X → Y} (h : FreeOn B wf) :
    FreeOn (B ×ˢ (Set.univ : Set Z)) fun lam p => wf lam p.1 :=
  h.comp (fun p => p.1) (fun _ hp => hp.1) fun _ _ =>
    ⟨fun x => x, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩

section Scales

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ}
  {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
  {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype T] [Fintype d] [DecidableEq T] [FiniteDimensional ℝ E] in
/-- Helper: the common kernel over an open set of states and numbers is the one over all of
them. -/
private theorem finrank_iInf_open_dsc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → V →ₗ[ℝ] E) (hΦ : ∀ x, AnalyticOnNhd ℝ (fun p => Φ p x) Set.univ) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ p, LinearMap.ker (Φ p) : Submodule ℝ V) ≤ r) :
    Module.finrank ℝ (⨅ p : U, LinearMap.ker (Φ p) : Submodule ℝ V) ≤ r := by
  obtain ⟨p₀, hp₀⟩ := hne
  refine (Submodule.finrank_mono fun x hx => (Submodule.mem_iInf _).2 fun p => ?_).trans hr
  exact LinearMap.mem_ker.2 (eq_zero_of_open_sca (hΦ x) hU hp₀
    (fun p hp => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨p, hp⟩)) p)

/-- Helper: **the scales of the layers,** with the gates of the layers and the gates `c` at the end
as further variables, for maps `Φ` that are analytic in the state and the numbers and affine in
the scales. The numbers of the layer `k` are free near the state with all rows `e₀` and the gates
`1`, as `ā_k > 0` there. -/
private theorem exists_scales_layers_dsc (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (Φ : (Fin L → ℝ) → Matrix T d ℝ × (T → Fin n → ℝ) → FreeNums F n → V →ₗ[ℝ] E)
    (hΦ : ∀ lam x, AnalyticOnNhd ℝ
      (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => Φ lam p.1 p.2 x) Set.univ)
    (haff : ∀ p y x, IsAffine_dsc fun lam => Φ lam p y x) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (Φ 1 p.1 p.2) : Submodule ℝ V) ≤ r)
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hB₀ : (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ B) :
    ∃ lam : Fin L → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ
      (⨅ p : (B ×ˢ (Set.univ : Set (Gates_sca T n L × (T → Fin n → ℝ))) :
          Set (Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ))),
        LinearMap.ker (Φ lam ((p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).1,
          (p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).2.2) (layerNums_sca F ε lam
            (p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).1
            (p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).2.1)) :
        Submodule ℝ V) ≤ r := by
  -- the maps are affine in the scales
  have haff' : ∀ lam p y, Φ lam p y
      = Φ 0 p y + ∑ k, lam k • (Φ (Pi.single k 1) p y - Φ 0 p y) := fun lam p y =>
    LinearMap.ext fun x => by
      rw [LinearMap.add_apply, LinearMap.sum_apply]
      exact (haff p y x).eq lam
  -- the numbers of the layer `k` are free near the input `N(n e₀)`, with its own RMSNorm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  choose c hc hce using fun k : Fin L =>
    exists_rms_const_sca (T := T) (hε k.castSucc) e₀ hn'
  choose N hN hfree using fun k => (F k).free (fun _ => c k) fun _ => hc k
  let X := Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)
  let BA : Set X := {p | p.1 ∈ B ∧ ∀ k, (∀ t, 0 < ∑ i, (p.2.1 k).1 t i)
    ∧ layerInput (.rms (ε k.castSucc)) (p.2.1 k).1 p.1 ∈ interior (N k)}
  have hg : ∀ k (p : X), AnalyticAt ℝ (fun p : X => p.2.1 k) p := fun k p =>
    analyticAt_pi_iff.1 (analyticAt_fst.comp_of_eq analyticAt_snd rfl) k
  have ha : ∀ k (p : X), AnalyticAt ℝ (fun p : X => (p.2.1 k).1) p := fun k p =>
    analyticAt_fst.comp_of_eq (hg k p) rfl
  have hBA : IsOpen BA := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h0 : AnalyticAt ℝ (fun p : X => p.1) p := analyticAt_fst
    refine (h0.continuousAt.eventually (hB.mem_nhds hp.1)).and
      (eventually_all.2 fun k => (eventually_all.2 fun t => ?_).and ?_)
    · have h1 : AnalyticAt ℝ (fun p : X => ∑ i, (p.2.1 k).1 t i) p :=
        Finset.analyticAt_fun_sum _ fun i _ => analyticAt_entry_sca (ha k p) t i
      exact h1.continuousAt.eventually (lt_mem_nhds ((hp.2 k).1 t))
    · exact (analyticAt_layerInput_sca (hε k.castSucc) (analyticAt_entry_sca (ha k p))
        (analyticAt_entry_sca analyticAt_fst)).continuousAt.eventually
        (isOpen_interior.mem_nhds (hp.2 k).2)
  have hBA₀ : ((Matrix.of fun _ => e₀, fun _ => (fun _ _ => 1, fun _ _ => 1), 0) : X) ∈ BA := by
    have h1 : ∑ _i : Fin n, (1 : ℝ) = n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨hB₀, fun k => ⟨fun _ => ?_, ?_⟩⟩
    · show 0 < ∑ _i : Fin n, (1 : ℝ)
      rwa [h1]
    · show Skips.rmsNorm (ε k.castSucc)
        (Matrix.of fun _ => (∑ _i : Fin n, (1 : ℝ)) • e₀ : Matrix T d ℝ) ∈ _
      rw [h1, hce k]
      exact mem_interior_iff_mem_nhds.2 (hN k)
  have hfree' : ∀ k, FreeOn BA fun lam (p : X) =>
      (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2.1 k).1 p.1) := fun k =>
    (((hfree k).mono interior_subset).comp_rms_sca (Z := Gates_sca T n L × (T → Fin n → ℝ))
      (hε k.castSucc) fun z t => ∑ i, (z.1 k).1 t i).mono fun p hp => hp.2 k
  have hnum : ∀ k lam, 0 < lam → AnalyticOnNhd ℝ (fun p : X =>
      (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2.1 k).1 p.1)) BA := fun k lam hlam p _ =>
    ((F k).analytic_num lam hlam _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_layerInput_sca (hε k.castSucc) (analyticAt_entry_sca (ha k p))
        (analyticAt_entry_sca analyticAt_fst)) rfl
  -- the state and all numbers, with the gates as numbers
  let ρ : X × (∀ k t', (F k).Y t') → (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n :=
    fun p => ((p.1.1, p.1.2.2), fun k => (p.1.2.1 k, p.2 k))
  have hρ : ∀ p, AnalyticAt ℝ ρ p := fun p => by
    have h1 : AnalyticAt ℝ (fun p : X × (∀ k t', (F k).Y t') => p.1.1) p :=
      analyticAt_fst.comp_of_eq analyticAt_fst rfl
    have h2 : AnalyticAt ℝ (fun p : X × (∀ k t', (F k).Y t') => p.1.2.2) p :=
      (analyticAt_snd.comp_of_eq analyticAt_snd rfl).comp_of_eq analyticAt_fst rfl
    have h3 : ∀ k, AnalyticAt ℝ (fun p : X × (∀ k t', (F k).Y t') => (p.1.2.1 k, p.2 k)) p :=
      fun k => ((hg k p.1).comp_of_eq analyticAt_fst rfl).prod
        (analyticAt_pi_iff.1 analyticAt_snd k)
    exact (h1.prod h2).prod (AnalyticAt.pi h3)
  have hΦ' : ∀ lam x p, AnalyticAt ℝ
      (fun p : X × (∀ k t', (F k).Y t') => Φ lam (ρ p).1 (ρ p).2 x) p := fun lam x p =>
    (hΦ lam x _ (Set.mem_univ _)).comp_of_eq (hρ p) rfl
  have key := exists_scales_linearMap (Yk := fun k => ∀ t', (F k).Y t') (V := V) (E := E) hBA
    (fun k lam p => (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2.1 k).1 p.1)) hfree' hnum
    (fun p => Φ 0 (ρ p).1 (ρ p).2)
    (fun k p => Φ (Pi.single k 1) (ρ p).1 (ρ p).2 - Φ 0 (ρ p).1 (ρ p).2)
    (fun x p _ => hΦ' 0 x p) (fun k x p _ => (hΦ' _ x p).fun_sub (hΦ' 0 x p)) r ?_
  · -- at the numbers of the layers
    obtain ⟨lam, hpos, hle⟩ := key
    refine ⟨lam, hpos, (Submodule.finrank_mono (le_iInf fun h => ?_)).trans hle⟩
    refine (iInf_le _ ⟨(h : X), h.2.1, trivial⟩).trans (le_of_eq ?_)
    exact congrArg LinearMap.ker (haff' lam _ _)
  · -- all scales `1`, all numbers independent
    let Φ₁ : X × (∀ k t', (F k).Y t') → V →ₗ[ℝ] E := fun p => Φ 1 (ρ p).1 (ρ p).2
    have h0 : (⨅ p, LinearMap.ker (Φ₁ p) : Submodule ℝ V)
        ≤ ⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n, LinearMap.ker (Φ 1 p.1 p.2) :=
      le_iInf fun p => iInf_le (fun p => LinearMap.ker (Φ₁ p))
        ((p.1.1, fun k => (p.2 k).1, p.1.2), fun k => (p.2 k).2)
    have h1 := finrank_iInf_open_dsc Φ₁ (fun x p _ => hΦ' 1 x p) (hBA.prod isOpen_univ)
      ⟨((Matrix.of fun _ => e₀, fun _ => (fun _ _ => 1, fun _ _ => 1), 0), 0), hBA₀, trivial⟩
      ((Submodule.finrank_mono h0).trans hr)
    refine (Submodule.finrank_mono (le_iInf fun p => (iInf_le _ p).trans (le_of_eq ?_))).trans h1
    have h2 := haff' 1 (ρ p).1 (ρ p).2
    simp only [Pi.one_apply, one_smul] at h2
    exact congrArg LinearMap.ker h2.symm

/-- Helper: **the scales of the layers and of all gates.** Let the maps `Φ λ ν (u, c) y` be analytic
in the state `u`, the gates `c` at the end and the free numbers `y` of the layers, and affine in the
scales `λ` of the layers and in the scale `ν` of the gates at the end. Then there are positive
scales, at which `c`, the gates and the numbers of the layers are those of the state `u`, with a
common kernel of at most the dimension that the maps have for independent numbers and the scales
`1`. -/
private theorem exists_scales_dsc (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (he₀ : e₀ ≠ 0)
    {r₀ : Fin n → ℝ} (hr₀ : ∀ i, 0 < r₀ i) (hli : LinearIndependent ℚ r₀)
    (Φ : (Fin L → ℝ) → ℝ → Matrix T d ℝ × (T → Fin n → ℝ) → FreeNums F n → V →ₗ[ℝ] E)
    (hΦ : ∀ lam nu x, AnalyticOnNhd ℝ
      (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => Φ lam nu p.1 p.2 x) Set.univ)
    (haff : ∀ p y x, IsAffine_dsc fun lam => Φ lam 1 p y x)
    (haff' : ∀ lam nu p y, Φ lam nu p y = Φ lam 0 p y + nu • (Φ lam 1 p y - Φ lam 0 p y)) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (Φ 1 1 p.1 p.2) : Submodule ℝ V) ≤ r) :
    ∃ (p p' : Fin L → Matrix d (Fin n) ℝ) (lam mu : Fin L → ℝ) (nu : ℝ), (∀ k, 0 < lam k) ∧ 0 < nu ∧
      Module.finrank ℝ (⨅ u : Matrix T d ℝ, LinearMap.ker
        (Φ lam nu (u, endRow εe (endPoint e₀ (nu • r₀)) u) (layerNums_sca F ε lam u fun k =>
          gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u))) : Submodule ℝ V) ≤ r := by
  -- the gates of the layer `k` are free on an open set `Bk k`, those at the end on `Be`; all these
  -- sets contain the state with the rows `e₀`
  choose p p' Bk hBk hBk₀ hgates using fun k => exists_open_gates_sca (T := T) (hεg k) he₀ n
  obtain ⟨Be, hBe, hBe₀, hend⟩ := exists_open_endRow_dsc (T := T) hn hεe he₀ hr₀ hli
  obtain ⟨B, hBdef⟩ : ∃ B, B = (⋂ k, Bk k) ∩ Be := ⟨_, rfl⟩
  have hB : IsOpen B := hBdef ▸ (isOpen_iInter_of_finite hBk).inter hBe
  have hB₀ : (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ B :=
    hBdef ▸ ⟨Set.mem_iInter.2 hBk₀, hBe₀⟩
  have hBB : ∀ k, B ⊆ Bk k := fun k => hBdef ▸ Set.inter_subset_left.trans (Set.iInter_subset Bk k)
  have hBB' : B ⊆ Be := hBdef ▸ Set.inter_subset_right
  -- first the scales of the layers
  obtain ⟨lam, hlam, hle⟩ := exists_scales_layers_dsc F hn hε (fun lam => Φ lam 1)
    (fun lam => hΦ lam 1) haff hr hB hB₀
  have hnums : ∀ x : Matrix T d ℝ × Gates_sca T n L,
      AnalyticAt ℝ (fun x : Matrix T d ℝ × Gates_sca T n L => layerNums_sca F ε lam x.1 x.2) x :=
    fun x => AnalyticAt.pi fun k => (analyticAt_pi_iff.1 analyticAt_snd k).prod
      (analyticAt_num_sca F hε k (hlam k) x)
  -- then the scale of the gates at the end
  have hρ : ∀ p : (Matrix T d ℝ × Gates_sca T n L) × (Unit → T → Fin n → ℝ),
      AnalyticAt ℝ (fun p : (Matrix T d ℝ × Gates_sca T n L) × (Unit → T → Fin n → ℝ) =>
        (((p.1.1, p.2 ()), layerNums_sca F ε lam p.1.1 p.1.2) :
          (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n)) p := fun p =>
    ((analyticAt_fst.comp_of_eq analyticAt_fst rfl).prod
      (analyticAt_pi_iff.1 analyticAt_snd ())).prod ((hnums p.1).comp_of_eq analyticAt_fst rfl)
  have hΦ' : ∀ nu x p, AnalyticAt ℝ
      (fun p : (Matrix T d ℝ × Gates_sca T n L) × (Unit → T → Fin n → ℝ) =>
        Φ lam nu (p.1.1, p.2 ()) (layerNums_sca F ε lam p.1.1 p.1.2) x) p := fun nu x p =>
    (hΦ lam nu x _ (Set.mem_univ _)).comp_of_eq (hρ p) rfl
  have key := exists_scales_linearMap (ι := Unit) (Yk := fun _ => T → Fin n → ℝ) (V := V) (E := E)
    (hB.prod (isOpen_univ (X := Gates_sca T n L)))
    (fun _ nu x => endRow εe (endPoint e₀ (nu • r₀)) x.1)
    (fun _ => (hend.mono hBB').fst_dsc)
    (fun _ nu _ x _ => (analyticAt_endRow_dsc hεe _ x.1).comp_of_eq analyticAt_fst rfl)
    (fun p => Φ lam 0 (p.1.1, p.2 ()) (layerNums_sca F ε lam p.1.1 p.1.2))
    (fun _ p => Φ lam 1 (p.1.1, p.2 ()) (layerNums_sca F ε lam p.1.1 p.1.2)
      - Φ lam 0 (p.1.1, p.2 ()) (layerNums_sca F ε lam p.1.1 p.1.2))
    (fun x p _ => hΦ' 0 x p) (fun _ x p _ => (hΦ' 1 x p).fun_sub (hΦ' 0 x p)) r
    ((Submodule.finrank_mono (le_iInf fun p => ?_)).trans hle)
  swap
  · refine (iInf_le _ ⟨(((p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).1,
      (p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).2.1),
      fun _ => (p : Matrix T d ℝ × Gates_sca T n L × (T → Fin n → ℝ)).2.2),
      ⟨p.2.1, trivial⟩, trivial⟩).trans (le_of_eq (congrArg LinearMap.ker ?_))
    rw [Fintype.sum_unique]
    exact add_sub_cancel _ _
  obtain ⟨nu, hnu, hle'⟩ := key
  -- then the scales of the gates of the layers
  have key' := exists_scales_gates_sca (V := V) (E := E) (r := r) hεg hB
    (fun k => (hgates k).mono (hBB k))
    (fun x => Φ lam (nu ()) (x.1, endRow εe (endPoint e₀ (nu () • r₀)) x.1)
      (layerNums_sca F ε lam x.1 x.2))
    (fun x y => (hΦ lam (nu ()) x _ (Set.mem_univ _)).comp_of_eq ((analyticAt_fst.prod
      ((analyticAt_endRow_dsc hεe _ y.1).comp_of_eq analyticAt_fst rfl)).prod (hnums y)) rfl)
    ((Submodule.finrank_mono (le_iInf fun p => (iInf_le _ p).trans
      (le_of_eq (congrArg LinearMap.ker ?_)))).trans hle')
  · obtain ⟨mu, -, hle''⟩ := key'
    refine ⟨p, p', lam, mu, nu (), hlam, hnu (),
      (Submodule.finrank_mono (le_iInf fun u => ?_)).trans hle''⟩
    exact iInf_le_of_le (u : Matrix T d ℝ) le_rfl
  · rw [Fintype.sum_unique]
    exact haff' lam (nu ()) _ _

end Scales

/-! ### From weights to free numbers -/

omit [Fintype T] in
/-- Helper: `Γ_ℓ` depends on the first-order quantities only through the values of `P_k` at the
components of the direction. -/
private theorem stateMove_congr_dsc {κ : Fin L → LayerSpec T d} {D D' : FirstOrder κ n}
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ha : D.a = D'.a) (hb : D.b = D'.b) (hΩ : D.Ω = D'.Ω) (ho : D.o = D'.o) (hV : D.V = D'.V)
    {w w' : LayerWts κ} (hP : ∀ k, D.P k (w k) = D'.P k (w' k)) (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) :
    D.state S = D'.state S ∧ D.stateMove S χ εg u (w, ζ) = D'.stateMove S χ εg u (w', ζ) := by
  obtain ⟨a, b, Ω, o, P, V⟩ := D
  obtain ⟨a', b', Ω', o', P', V'⟩ := D'
  dsimp only at ha hb hΩ ho hV hP
  subst ha hb hΩ ho hV
  have h1 : ∀ k, FirstOrder.outMove ⟨a, b, Ω, o, P, V⟩ S χ εg u (w, ζ) k
      = FirstOrder.outMove ⟨a, b, Ω, o, P', V⟩ S χ εg u (w', ζ) k := fun k => by
    simp only [FirstOrder.outMove, hP k]
    rfl
  refine ⟨rfl, funext fun ℓ => ?_⟩
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [FirstOrder.stateMove_succ, FirstOrder.stateMove_succ, ih, h1]
    rfl

omit [Fintype T] in
/-- Helper: `Λ` depends on the first-order quantities and the direction only through `Δ_L`, `Γ_L`
and the block differences `ψ̇`. -/
private theorem endMove_congr_dsc {κ : Fin L → LayerSpec T d} {D D' : FirstOrder κ n}
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (εe : ℝ) (φ : Matrix d (Fin n) ℝ) (c : T → Fin n → ℝ) (u : Matrix T d ℝ)
    (h : D.state S = D'.state S) {η η' : LayerWts κ × (Fin L → GateIn n d)}
    (h' : D.stateMove S χ εg u η (Fin.last L) = D'.stateMove S χ εg u η' (Fin.last L))
    (ψ : Matrix (Fin n × d) (Fin n) ℝ) :
    D.endMove S χ εg εe φ c u (η, ψ) = D'.endMove S χ εg εe φ c u (η', ψ) := by
  have h1 : D.lastMove S χ εg u η = D'.lastMove S χ εg u η' := h'
  have h2 : D.sumMove S χ εg u η = D'.sumMove S χ εg u η' := by
    rw [FirstOrder.sumMove_apply, FirstOrder.sumMove_apply, h']
  ext t j
  simp only [FirstOrder.endMove, LinearMap.coe_mk, AddHom.coe_mk, h, h1, h2]

omit [Fintype T] in
/-- Helper: `Λ` is affine in the scale `ν` of the matrix at the end. -/
private theorem endMove_scale_dsc {κ : Fin L → LayerSpec T d} (D : FirstOrder κ n)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (εe : ℝ) (f : d → ℝ) (r : Fin n → ℝ) (nu : ℝ) (c : T → Fin n → ℝ)
    (u : Matrix T d ℝ) :
    D.endMove S χ εg εe (endPoint f (nu • r)) c u
      = D.endMove S χ εg εe (endPoint f ((0 : ℝ) • r)) c u
        + nu • (D.endMove S χ εg εe (endPoint f ((1 : ℝ) • r)) c u
          - D.endMove S χ εg εe (endPoint f ((0 : ℝ) • r)) c u) := by
  have h1 : ∀ nu : ℝ, endPoint f (nu • r) = nu • endPoint f r := fun nu => by
    ext j i
    exact mul_assoc _ _ _
  refine LinearMap.ext fun η => ?_
  ext t j
  simp only [h1, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, FirstOrder.endMove, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply, Matrix.mul_smul, smul_eq_mul, zero_mul, one_mul, add_zero, mul_add,
    Finset.sum_add_distrib, add_mul]
  have h2 : ∀ g : Fin n → ℝ, ∑ i, c t i * (1 - c t i) * (nu * g i)
      = nu * ∑ i, c t i * (1 - c t i) * g i := fun g => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  ring

section Weights

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ}
  {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))

/-- Helper: **`Δ` and `Γ` at the weights with the scales** `lam` of the layers and `mu` of the
gates, along a direction with the same scales, are `Δ` and `Γ` at free numbers, taken at the numbers
of the layers and the gates. -/
private theorem stateMove_trueData_dsc (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (p p' : Fin L → Matrix d (Fin n) ℝ) {lam : Fin L → ℝ} (hlam : ∀ k, 0 < lam k)
    (mu : Fin L → ℝ) (u : Matrix T d ℝ) (w : LayerWts κ) (ζ : Fin L → GateIn n d) :
    (trueData κ (.rms ε) εg (fun k => (F k).scale (lam k) (q k))
        (fun k => (mu k • p k, mu k • p' k, φ k)) u).state S
      = (freeData F (.rms ε) εg φ lam u (layerNums_sca F ε lam u fun k =>
          gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u))).state S
    ∧ (trueData κ (.rms ε) εg (fun k => (F k).scale (lam k) (q k))
        (fun k => (mu k • p k, mu k • p' k, φ k)) u).stateMove S (.rms ε) εg u
        (fun k => (F k).scale (lam k) (w k), ζ)
      = (freeData F (.rms ε) εg φ lam u (layerNums_sca F ε lam u fun k =>
          gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u))).stateMove S (.rms ε) εg u
          (w, ζ) := by
  -- the input of the layer `k` at the gates
  let v : Fin L → Matrix T d ℝ := fun k =>
    layerInput (.rms (ε k.castSucc)) (gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u)).1 u
  have ho : ∀ k, (κ k).out ((F k).scale (lam k) (q k)) (v k)
      = (F k).o (v k, (F k).num (lam k) (v k)) := fun k => (F k).out_eq (lam k) (hlam k) _
  have hV : ∀ k, (fderiv ℝ ((κ k).out ((F k).scale (lam k) (q k))) (v k)).toLinearMap
      = (F k).V₀ (v k, (F k).num (lam k) (v k))
        + lam k • (F k).V₁ (v k, (F k).num (lam k) (v k)) := fun k =>
    LinearMap.ext fun x => (F k).fderiv_input (lam k) (hlam k) _ x
  have hP : ∀ k, (fderiv ℝ (fun q' => (κ k).out q' (v k))
        ((F k).scale (lam k) (q k))).toLinearMap ((F k).scale (lam k) (w k))
      = ((F k).P₀ (v k, (F k).num (lam k) (v k))
        + lam k • (F k).P₁ (v k, (F k).num (lam k) (v k))) (w k) := fun k =>
    (F k).fderiv_weights (lam k) (hlam k) _ (w k)
  exact stateMove_congr_dsc (D := trueData κ (.rms ε) εg (fun k => (F k).scale (lam k) (q k))
      (fun k => (mu k • p k, mu k • p' k, φ k)) u)
    (D' := freeData F (.rms ε) εg φ lam u (layerNums_sca F ε lam u fun k =>
      gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u))) S
    (w := fun k => (F k).scale (lam k) (w k)) (w' := w) rfl rfl rfl (funext ho) (funext hV) hP
    (.rms ε) εg u ζ

/-- Helper: the directions of the layers with the scales `lam` are all directions. -/
private theorem exists_scaleMap_dsc {lam : Fin L → ℝ} (hlam : ∀ k, 0 < lam k) :
    ∃ S₁ : LayerWts κ →ₗ[ℝ] LayerWts κ, Function.Surjective S₁ ∧
      ∀ w, S₁ w = fun k => (F k).scale (lam k) (w k) :=
  ⟨LinearMap.pi fun k => (F k).scale (lam k) ∘ₗ LinearMap.proj k,
    LinearMap.injective_iff_surjective.1 fun _ _ h => funext fun k =>
      (F k).scale_injective (lam k) (hlam k) (congrFun h k), fun _ => rfl⟩

omit [Fintype T] [Fintype d] [DecidableEq T] in
/-- Helper: the common kernel of maps in other coordinates. -/
private theorem finrank_iInf_equiv_dsc {ι V V' E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] [AddCommGroup E] [Module ℝ E]
    {G : ι → V' →ₗ[ℝ] E} {H : ι → V →ₗ[ℝ] E} (e : V ≃ₗ[ℝ] V') (h : ∀ i x, G i (e x) = H i x) :
    Module.finrank ℝ (⨅ i, LinearMap.ker (H i) : Submodule ℝ V)
      ≤ Module.finrank ℝ (⨅ i, LinearMap.ker (G i) : Submodule ℝ V') := by
  rw [← LinearEquiv.finrank_map_eq e]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2
    ((h i x).trans (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx i)))

/-- Helper: **the choice of all scales,** `exists_scales_dsc`, for a space of directions without a
norm. -/
private theorem exists_scales_module_dsc {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (he₀ : e₀ ≠ 0)
    {r₀ : Fin n → ℝ} (hr₀ : ∀ i, 0 < r₀ i) (hli : LinearIndependent ℚ r₀)
    (Φ : (Fin L → ℝ) → ℝ → Matrix T d ℝ × (T → Fin n → ℝ) → FreeNums F n → V →ₗ[ℝ] E)
    (hΦ : ∀ lam nu x, AnalyticOnNhd ℝ
      (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => Φ lam nu p.1 p.2 x) Set.univ)
    (haff : ∀ p y x, IsAffine_dsc fun lam => Φ lam 1 p y x)
    (haff' : ∀ lam nu p y, Φ lam nu p y = Φ lam 0 p y + nu • (Φ lam 1 p y - Φ lam 0 p y)) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (Φ 1 1 p.1 p.2) : Submodule ℝ V) ≤ r) :
    ∃ (p p' : Fin L → Matrix d (Fin n) ℝ) (lam mu : Fin L → ℝ) (nu : ℝ), (∀ k, 0 < lam k) ∧ 0 < nu ∧
      Module.finrank ℝ (⨅ u : Matrix T d ℝ, LinearMap.ker
        (Φ lam nu (u, endRow εe (endPoint e₀ (nu • r₀)) u) (layerNums_sca F ε lam u fun k =>
          gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u))) : Submodule ℝ V) ≤ r := by
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  obtain ⟨p, p', lam, mu, nu, hlam, hnu, hle⟩ := exists_scales_dsc F hn hε hεg hεe he₀ hr₀ hli
    (fun lam nu x y => Φ lam nu x y ∘ₗ e.symm.toLinearMap)
    (fun lam nu x => hΦ lam nu (e.symm x)) (fun x y v => haff x y (e.symm v))
    (fun lam nu x y => by
      rw [← LinearMap.sub_comp, ← LinearMap.smul_comp, ← LinearMap.add_comp, ← haff'])
    ((finrank_iInf_equiv_dsc e.symm fun _ _ => rfl).trans hr)
  exact ⟨p, p', lam, mu, nu, hlam, hnu, (finrank_iInf_equiv_dsc e fun _ v =>
    congrArg (Φ lam nu _ _) (e.symm_apply_apply v)).trans hle⟩

omit [Fintype T] [Fintype d] [DecidableEq T] in
/-- Helper: the common kernel of maps `G u`, through the maps `G u ∘ S` with `S` onto. -/
private theorem finrank_iInf_comp_dsc {ι V E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup E] [Module ℝ E] {G H : ι → V →ₗ[ℝ] E} (S : V →ₗ[ℝ] V)
    (hS : Function.Surjective S) (h : ∀ u x, G u (S x) = H u x) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ u, LinearMap.ker (H u) : Submodule ℝ V) ≤ r) :
    Module.finrank ℝ (⨅ u, LinearMap.ker (G u) : Submodule ℝ V) ≤ r := by
  refine ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le S _)).trans hr
  intro x hx
  obtain ⟨x', rfl⟩ := hS x
  exact ⟨x', (Submodule.mem_iInf _).2 fun u => LinearMap.mem_ker.2
    ((h u x').symm.trans (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx u))), rfl⟩

/-- Helper: **directions that move no layer:** if on a space `K` of directions the component in the
weights of the layers is injective and moves no layer at free numbers, the dimension of `K` is at
most the sum of the layer symmetries. -/
private theorem finrank_le_sym_dsc {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (K : Submodule ℝ V) (l : V →ₗ[ℝ] LayerWts κ) (hinj : ∀ x ∈ K, l x = 0 → x = 0)
    (h : ∀ x ∈ K, ∀ k v (y : ∀ t', (F k).Y t'), ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (l x k) = 0) :
    Module.finrank ℝ K ≤ ∑ k, sym k := by
  -- the directions of the layer `k` that do not move it
  let W : ∀ k, Submodule ℝ (κ k).Wt := fun k =>
    ⨅ p : Matrix T d ℝ × ∀ t', (F k).Y t', LinearMap.ker ((F k).P₀ p + (F k).P₁ p)
  have hW : ∀ k, Module.finrank ℝ (W k) ≤ sym k := fun k => by
    refine (F k).finrank_flat_le (W k) fun η hη v y y' => ?_
    have h5 := fun p => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη p)
    rw [h5, h5]
  let l' : K →ₗ[ℝ] ∀ k, W k := LinearMap.pi fun k =>
    ((LinearMap.proj k ∘ₗ l) ∘ₗ K.subtype).codRestrict (W k)
      fun x => (Submodule.mem_iInf _).2 fun p => LinearMap.mem_ker.2 (h x x.2 k p.1 p.2)
  have hl : Function.Injective l' := (injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (hinj x x.2 (funext fun k => congrArg Subtype.val (congrFun hx k)))
  calc Module.finrank ℝ K ≤ Module.finrank ℝ (∀ k, W k) :=
        LinearMap.finrank_le_finrank_of_injective hl
    _ = ∑ k, Module.finrank ℝ (W k) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ k, sym k := Finset.sum_le_sum fun k _ => hW k

/-- The map `𝟏^⊤ Γ_L` at free numbers and at the scales `lam`, on the directions that are left. -/
private noncomputable def sumFree_dsc (M : MixMap n) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ) (u : Matrix T d ℝ)
    (y : FreeNums F n) : (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) →ₗ[ℝ] Matrix T d ℝ :=
  (freeData F (.rms ε) εg φ lam u y).sumMove M.S (.rms ε) εg u ∘ₗ leftIncl M κ

/-- The map `Λ` at free numbers, with the gates `c` at the end, on the directions that are left. -/
private noncomputable def endFree_dsc (M : MixMap n) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (εe : ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (φe : Matrix d (Fin n) ℝ) (lam : Fin L → ℝ)
    (x : Matrix T d ℝ × (T → Fin n → ℝ)) (y : FreeNums F n) :
    ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)) →ₗ[ℝ]
      Matrix T d ℝ :=
  (freeData F (.rms ε) εg φ lam x.1 y).endMove M.S (.rms ε) εg εe φe x.2 x.1
    ∘ₗ (leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype

/-- Helper: `Λ` at free numbers is affine in the scales of the layers. -/
private theorem isAffine_endFree_dsc (M : MixMap n) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (εe : ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (φe : Matrix d (Fin n) ℝ)
    (x : Matrix T d ℝ × (T → Fin n → ℝ)) (y : FreeNums F n)
    (η : (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)) :
    IsAffine_dsc fun lam => endFree_dsc F M ε εg εe φ φe lam x y η :=
  isAffine_endMove_dsc F M (.rms ε) εg φ x.1 y εe φe x.2
    ((leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype η)

/-- Helper: `Λ` at free numbers is affine in the scale `ν` of the matrix at the end. -/
private theorem endFree_scale_dsc (M : MixMap n) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (εe : ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (f : d → ℝ) (r : Fin n → ℝ) (lam : Fin L → ℝ) (nu : ℝ)
    (x : Matrix T d ℝ × (T → Fin n → ℝ)) (y : FreeNums F n) :
    endFree_dsc F M ε εg εe φ (endPoint f (nu • r)) lam x y
      = endFree_dsc F M ε εg εe φ (endPoint f ((0 : ℝ) • r)) lam x y
        + nu • (endFree_dsc F M ε εg εe φ (endPoint f ((1 : ℝ) • r)) lam x y
          - endFree_dsc F M ε εg εe φ (endPoint f ((0 : ℝ) • r)) lam x y) :=
  LinearMap.ext fun η => LinearMap.congr_fun
    (endMove_scale_dsc (freeData F (.rms ε) εg φ lam x.1 y) M.S (.rms ε) εg εe f r nu x.2 x.1)
    ((leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype η)

/-- Helper: `𝟏^⊤ Γ_L` at free numbers is analytic in the state and the numbers. -/
private theorem analyticOnNhd_sumFree_dsc (M : MixMap n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (lam : Fin L → ℝ) (η : LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) :
    AnalyticOnNhd ℝ (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n =>
      sumFree_dsc F M ε εg φ lam p.1.1 p.2 η) Set.univ := fun z _ => by
  have h1 : AnalyticAt ℝ (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => p.1.1) z :=
    analyticAt_fst.comp_of_eq analyticAt_fst rfl
  have h2 := analyticData_free_sca F hε hεg φ lam h1 (y := fun p => p.2)
    (analyticAt_pi_iff.1 analyticAt_snd)
  exact analyticAt_sumMove_dsc h2 M hεg hε (leftIncl M κ η)

/-- Helper: `Λ` at free numbers is analytic in the state, the gates at the end and the numbers. -/
private theorem analyticOnNhd_endFree_dsc (M : MixMap n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (φe : Matrix d (Fin n) ℝ) (lam : Fin L → ℝ)
    (η : (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)) :
    AnalyticOnNhd ℝ (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n =>
      endFree_dsc F M ε εg εe φ φe lam p.1 p.2 η) Set.univ := fun z _ => by
  have h1 : AnalyticAt ℝ (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => p.1.1) z :=
    analyticAt_fst.comp_of_eq analyticAt_fst rfl
  have h2 := analyticData_free_sca F hε hεg φ lam h1 (y := fun p => p.2)
    (analyticAt_pi_iff.1 analyticAt_snd)
  have h3 : AnalyticAt ℝ (fun p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n => p.1.2) z :=
    analyticAt_snd.comp_of_eq analyticAt_fst rfl
  exact analyticAt_endMove_dsc h2 M hεg hε hεe φe
    (fun t i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h3 t) i)
    ((leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype η)

/-- Helper: **the common kernel of `𝟏^⊤ Γ_L` at the scales `1` and at independent numbers:** no
connection parameter moves, and every layer moves along its symmetries only. -/
private theorem finrank_ker_sumFree_dsc (M : MixMap n) (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {φ : Fin L → Matrix d (Fin n × Fin n) ℝ} (hφ : M.Detects {1} εg φ) :
    Module.finrank ℝ (⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (sumFree_dsc F M ε εg φ 1 p.1.1 p.2) :
        Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)) ≤ ∑ k, sym k := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ),
    K = ⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (sumFree_dsc F M ε εg φ 1 p.1.1 p.2) := ⟨_, rfl⟩
  rw [← hK]
  have h1 : ∀ x ∈ K, x.2 = 0 ∧ ∀ k v (y : ∀ t', (F k).Y t'),
      ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (x.1 k) = 0 := fun x hx =>
    eq_zero_of_lastMove_freeData M F hn hε hεg (Set.mem_singleton _) hφ x.1 x.2 fun u y c hc => by
      rw [hK] at hx
      have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ((u, 0), y))
      rw [Set.mem_singleton_iff.1 hc]
      simp only [Pi.one_apply, one_smul]
      exact (FirstOrder.sumMove_apply _ _ _ _ _ _).symm.trans h2
  exact finrank_le_sym_dsc F K (LinearMap.fst ℝ _ _) (fun x hx h0 => Prod.ext h0 (h1 x hx).1)
    fun x hx => (h1 x hx).2

/-- Helper: **the common kernel of `Λ` at the scales `1` and at independent numbers:** `Γ_L = 0` and
the block differences at the end vanish, so no connection parameter moves, and every layer moves
along its symmetries only. -/
private theorem finrank_ker_endFree_dsc (M : MixMap n) (hn : 1 ≤ n) (hL : 1 ≤ L)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) {C : Set (Fin n → ℝ)} (hC : (1 : Fin n → ℝ) ∈ C)
    {φ : Fin L → Matrix d (Fin n × Fin n) ℝ} (hφ : M.Detects C εg φ) (φe : Matrix d (Fin n) ℝ) :
    Module.finrank ℝ (⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (endFree_dsc F M ε εg εe φ φe 1 p.1 p.2) :
        Submodule ℝ ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)))
      ≤ ∑ k, sym k := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
      × blockDiffs n d (Fin n)),
    K = ⨅ p : (Matrix T d ℝ × (T → Fin n → ℝ)) × FreeNums F n,
      LinearMap.ker (endFree_dsc F M ε εg εe φ φe 1 p.1 p.2) := ⟨_, rfl⟩
  rw [← hK]
  have h1 : ∀ x ∈ K, (∀ u y, (freeData F (.rms ε) εg φ 1 u y).lastMove M.S (.rms ε) εg u
      (leftIncl M κ x.1) = 0) ∧ (x.2 : Matrix (Fin n × d) (Fin n) ℝ) = 0 := fun x hx =>
    eq_zero_of_endMove_freeData M F hn hL hε hεe φ φe (leftIncl M κ x.1) x.2 fun u y c => by
      rw [hK] at hx
      exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ((u, c), y))
  have h2 : ∀ x ∈ K, x.1.2 = 0 ∧ ∀ k v (y : ∀ t', (F k).Y t'),
      ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (x.1.1 k) = 0 := fun x hx =>
    eq_zero_of_lastMove_freeData M F hn hε hεg hC hφ x.1.1 x.1.2 fun u y c _ =>
      Finset.sum_eq_zero fun i _ =>
        (congrArg (c i • ·) (congrFun ((h1 x hx).1 u y) i)).trans (smul_zero _)
  exact finrank_le_sym_dsc F K (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)
    (fun x hx h0 => Prod.ext (Prod.ext h0 (h2 x hx).1) (Subtype.ext (h1 x hx).2))
    fun x hx => (h2 x hx).2

end Weights

end Helpers

/-! ### The theorems -/

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {n L : ℕ}

/-- **Weights with few solutions of `𝟏^⊤ Γ_L = 0`.** -/
theorem exists_finrank_sumMove_le (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 1 ≤ Fintype.card d) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {φ : Fin L → Matrix d (Fin n × Fin n) ℝ} (hφ : M.Detects {1} εg φ) :
    ∃ (w : LayerWts κ) (g : Fin L → GateBar n d), Module.finrank ℝ
      (⨅ u, LinearMap.ker ((trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u
        ∘ₗ leftIncl M κ) : Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ))
        ≤ ∑ ℓ, sym ℓ := by
  obtain ⟨j₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : d → ℝ, e₀ ≠ 0 := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h j₀)⟩
  choose q hq using fun ℓ => hfree ℓ e₀ he₀
  let F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k) := fun k => (hq k).some
  obtain ⟨r₀, hr₀, hli⟩ := exists_pos_independent_sca (Fin n)
  -- the scales; there are no gates at the end, so the maps contain neither `c` nor `ν`
  obtain ⟨p, p', lam, mu, nu, hlam, -, hle⟩ := exists_scales_module_dsc F
    (V := LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) (E := Matrix T d ℝ)
    hn hε hεg one_pos he₀ hr₀ hli (fun lam _ x y => sumFree_dsc F M ε εg φ lam x.1 y)
    (fun lam _ η => analyticOnNhd_sumFree_dsc F M hε hεg φ lam η)
    (fun x y η => isAffine_sumMove_dsc F M (.rms ε) εg φ x.1 y (leftIncl M κ η))
    (fun _ _ _ _ => by rw [sub_self, smul_zero, add_zero])
    (finrank_ker_sumFree_dsc F M hn hε hεg hφ)
  refine ⟨fun k => (F k).scale (lam k) (q k), fun k => (mu k • p k, mu k • p' k, φ k), ?_⟩
  obtain ⟨S₁, hS₁, hS₁'⟩ := exists_scaleMap_dsc F hlam
  refine finrank_iInf_comp_dsc (S₁.prodMap LinearMap.id)
    (Prod.map_surjective.2 ⟨hS₁, Function.surjective_id⟩) (fun u x => ?_) hle
  have h1 := (stateMove_trueData_dsc F M.S ε εg φ p p' hlam mu u x.1
    fun ℓ => (x.2 ℓ : GateIn n d)).2
  rw [← hS₁' x.1] at h1
  show FirstOrder.sumMove _ _ _ _ _ (S₁ x.1, fun ℓ => (x.2 ℓ : GateIn n d))
    = FirstOrder.sumMove _ _ _ _ _ (x.1, fun ℓ => (x.2 ℓ : GateIn n d))
  rw [FirstOrder.sumMove_apply, FirstOrder.sumMove_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (congrFun h1 (Fin.last L)) i

/-- **Weights with few solutions of `Λ = 0`,** with gates at the end. -/
theorem exists_finrank_endMove_le (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (hd : 1 ≤ Fintype.card d) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {C : Set (Fin n → ℝ)} (hC : (1 : Fin n → ℝ) ∈ C) {φ : Fin L → Matrix d (Fin n × Fin n) ℝ}
    (hφ : M.Detects C εg φ) :
    ∃ (w : LayerWts κ) (g : Fin L → GateBar n d) (f : d → ℝ) (r : Fin n → ℝ), f ≠ 0
      ∧ (∀ i, 0 < r i) ∧ Function.Injective r ∧ Module.finrank ℝ
      (⨅ u, LinearMap.ker ((trueData κ (.rms ε) εg w g u).endMove M.S (.rms ε) εg εe (endPoint f r)
          (endRow εe (endPoint f r) u) u
        ∘ₗ (leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype) :
        Submodule ℝ ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)))
        ≤ ∑ ℓ, sym ℓ := by
  obtain ⟨j₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : d → ℝ, e₀ ≠ 0 := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h j₀)⟩
  choose q hq using fun ℓ => hfree ℓ e₀ he₀
  let F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k) := fun k => (hq k).some
  obtain ⟨r₀, hr₀, hli⟩ := exists_pos_independent_sca (Fin n)
  -- the scales of the layers, of the gates at the end, and of the gates of the layers
  obtain ⟨p, p', lam, mu, nu, hlam, hnu, hle⟩ := exists_scales_module_dsc F
    (V := (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n))
    (E := Matrix T d ℝ) hn hε hεg hεe he₀ hr₀ hli
    (fun lam nu x y => endFree_dsc F M ε εg εe φ (endPoint e₀ (nu • r₀)) lam x y)
    (fun lam nu η => analyticOnNhd_endFree_dsc F M hε hεg hεe φ _ lam η)
    (fun x y η => isAffine_endFree_dsc F M ε εg εe φ _ x y η)
    (fun lam nu x y => endFree_scale_dsc F M ε εg εe φ e₀ r₀ lam nu x y)
    (finrank_ker_endFree_dsc F M hn hL hε hεg hεe hC hφ _)
  refine ⟨fun k => (F k).scale (lam k) (q k), fun k => (mu k • p k, mu k • p' k, φ k), e₀, nu • r₀,
    he₀, fun i => mul_pos hnu (hr₀ i),
    fun i j h => hli.injective (mul_left_cancel₀ hnu.ne' h), ?_⟩
  obtain ⟨S₁, hS₁, hS₁'⟩ := exists_scaleMap_dsc F hlam
  refine finrank_iInf_comp_dsc ((S₁.prodMap LinearMap.id).prodMap LinearMap.id)
    (Prod.map_surjective.2 ⟨Prod.map_surjective.2 ⟨hS₁, Function.surjective_id⟩,
      Function.surjective_id⟩) (fun u x => ?_) hle
  have h1 := stateMove_trueData_dsc F M.S ε εg φ p p' hlam mu u x.1.1
    fun ℓ => (x.1.2 ℓ : GateIn n d)
  rw [← hS₁' x.1.1] at h1
  exact endMove_congr_dsc M.S (.rms ε) εg εe _ _ u h1.1 (congrFun h1.2 _) _

end HyperLatent
