import HyperLatent.Deployed.Upper
import HyperLatent.Deployed.Bounded
import HyperLatent.Deployed.Scales
import HyperLatent.Deployed.DetectSteps
import HyperLatent.Deployed.DetectExact

/-!
# The functional dimension of mHC as deployed, for abstract layers

Paper, Appendix D.2, Theorem 14, for layers with free forms and symmetries
(`HyperLatent/Layers/FreeForm.lean`, `HyperLatent/Layers/Spec.lean`). The upper bounds are in
`HyperLatent/Deployed/Upper.lean`. For the lower bounds let the writes tend to zero: the limit of
the rescaled derivatives has a kernel of dimension at most `d (d - 1)/2 + layer symmetries` on the
directions that are left, at suitable weights.

* `ae_funDimOf_mhcFamWith`: a mixing map that sees all logits but the redundant ones through the sum
  of the streams.
* `ae_funDimOf_mhcEndFam`: gates at the end, and a mixing map that sees them through the rows of a
  set `C` with `𝟏^⊤ ∈ C`.
-/

namespace HyperLatent

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {n L : ℕ}

/-! ### The sum of the streams at the end -/

/-- The directions of all parameters whose components at the connection parameters are those that
are left, with the sum of the streams at the end. -/
private abbrev LeftDirs_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (dIn dOut : Type) : Type :=
  Matrix dIn d ℝ × (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × Matrix d dOut ℝ

omit [Fintype T] [DecidableEq T] in
/-- The inclusion of the directions that are left is injective. -/
private theorem leftIncl_injective_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) :
    Function.Injective (leftIncl M κ) := fun η η' h => by
  have h2 : η.1 = η'.1 := congrArg (fun p : LayerWts κ × (Fin L → GateIn n d) => p.1) h
  have h3 : (fun ℓ => (η.2 ℓ : GateIn n d)) = fun ℓ => (η'.2 ℓ : GateIn n d) :=
    congrArg (fun p : LayerWts κ × (Fin L → GateIn n d) => p.2) h
  exact Prod.ext h2 (funext fun ℓ => Subtype.ext (congrFun h3 ℓ))

/-- **The rescaled directions that are left,** as directions of the parameters. -/
private noncomputable def leftDir_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (τ : ℝ) :
    LeftDirs_dfu M κ dIn dOut →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) :=
  stepDir κ n τ ∘ₗ LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap (leftIncl M κ) LinearMap.id)

omit [Fintype T] [DecidableEq T] in
/-- The rescaling is injective on the directions that are left, for `τ ≠ 0`. -/
private theorem leftDir_injective_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) {τ : ℝ}
    (hτ : τ ≠ 0) : Function.Injective (leftDir_dfu (dIn := dIn) (dOut := dOut) M κ τ) :=
  (stepDir_injective κ n hτ).comp (Function.injective_id.prodMap
    ((leftIncl_injective_dfu M κ).prodMap Function.injective_id))

omit [Fintype T] [DecidableEq T] in
/-- The directions of the layers and their connections that are left have the codimension
`connRedundant`. -/
private theorem finrank_mid_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    (hL : 1 ≤ L) :
    Module.finrank ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
        + connRedundant M.red n (Fintype.card d) L
      = Module.finrank ℝ (LayerWts κ × (Fin L → GateIn n d)) := by
  have h1 : Module.finrank ℝ (∀ ℓ : Fin L, leftGateDirs M d ℓ)
      + connRedundant M.red n (Fintype.card d) L = Module.finrank ℝ (Fin L → GateIn n d) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← sum_leftRedundant _ _ _ hL,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => finrank_leftGateDirs_add M hn ℓ
  rw [Module.finrank_prod, Module.finrank_prod, ← h1, add_assoc]

omit [Fintype T] [DecidableEq T] in
/-- **The directions that are left have the codimension `connRedundant`.** -/
private theorem finrank_leftDirs_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    (hL : 1 ≤ L) :
    Module.finrank ℝ (LeftDirs_dfu M κ dIn dOut) + connRedundant M.red n (Fintype.card d) L
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  have h1 := finrank_mid_dfu M κ hn hL
  have h2 : Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))
      = Module.finrank ℝ (Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d))
        × Matrix d dOut ℝ) := rfl
  have h3 : Module.finrank ℝ (LeftDirs_dfu M κ dIn dOut) = Module.finrank ℝ (Matrix dIn d ℝ)
      + (Module.finrank ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
        + Module.finrank ℝ (Matrix d dOut ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod]
  have h4 : Module.finrank ℝ (Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d))
      × Matrix d dOut ℝ) = Module.finrank ℝ (Matrix dIn d ℝ)
        + (Module.finrank ℝ (LayerWts κ × (Fin L → GateIn n d))
          + Module.finrank ℝ (Matrix d dOut ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod (R := ℝ) (M := LayerWts κ × (Fin L → GateIn n d))]
  rw [h2, h3, h4]
  omega

/-- **The limit of the rescaled derivatives,** the expression of Lemma 7 with `m = n` and
`Ψ = 𝟏^⊤ Γ_L`, as a linear map of the directions that are left. -/
private noncomputable def limitMap_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (χ : HiddenNorm L) (εg : Fin L → ℝ) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (g : Fin L → GateBar n d) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    LeftDirs_dfu M κ dIn dOut →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
      ((n : ℝ) • (x * η.1)
        + ((trueData κ χ εg w g (x * E)).sumMove M.S χ εg (x * E) ∘ₗ leftIncl M κ) η.2.1) * D
    + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * η.2.2
  map_add' η η' := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
        ((n : ℝ) • (x * (η.1 + η'.1)) + ((trueData κ χ εg w g (x * E)).sumMove M.S χ εg (x * E)
          ∘ₗ leftIncl M κ) (η.2.1 + η'.2.1)) * D
      + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * (η.2.2 + η'.2.2) = _
    rw [Matrix.mul_add, smul_add, map_add (_ ∘ₗ leftIncl M κ), add_add_add_comm, map_add,
      Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  map_smul' c η := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
        ((n : ℝ) • (x * (c • η.1)) + ((trueData κ χ εg w g (x * E)).sumMove M.S χ εg (x * E)
          ∘ₗ leftIncl M κ) (c • η.2.1)) * D
      + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * (c • η.2.2) = _
    rw [Matrix.mul_smul, smul_comm (n : ℝ) c, map_smul (_ ∘ₗ leftIncl M κ), ← smul_add, map_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, RingHom.id_apply]

omit [Fintype T] [DecidableEq T] in
/-- Under pre-RMSNorm the solutions of `Ψ(u) η = u Ξ''` are the solutions of `Ψ(u) η = 0`. -/
private theorem layerSolutions_rms_dfu {V : Type*} [AddCommGroup V] [Module ℝ V] (ε : ℝ)
    (Ψ : Matrix T d ℝ → V →ₗ[ℝ] Matrix T d ℝ) :
    layerSolutions (.rms ε) Ψ = ⨅ u, LinearMap.ker (Ψ u) := by
  ext η
  rw [Submodule.mem_iInf]
  constructor
  · rintro ⟨Ξ, h0, h⟩ u
    rw [LinearMap.mem_ker, h u, h0 fun h => Normalization.noConfusion h, Matrix.mul_zero]
  · exact fun h => ⟨0, fun _ => rfl, fun u => by rw [Matrix.mul_zero]; exact h u⟩

/-- Ends of rank `d`. -/
private theorem exists_ends_dfu (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ), E.rank = Fintype.card d
      ∧ D.rank = Fintype.card d := by
  obtain ⟨E, hE⟩ := (generically_rank_fd hIn).exists_mem
  obtain ⟨D, hD⟩ := (generically_rank_fd hOut).exists_mem
  exact ⟨E, Dᵀ, hE, by rw [Matrix.rank_transpose, hD]⟩

/-- **Weights with few flat directions,** with the sum of the streams at the end. -/
private theorem exists_finrank_flatOf_mhcFamWith_le_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hd : 1 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {φ : Fin L → Matrix d (Fin n × Fin n) ℝ} (hφ : M.Detects {1} εg φ) :
    ∃ θ₀ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)),
      Module.finrank ℝ (flatOf (mhcFamWith (T := T) M.S κ (.rms ε) εg) θ₀)
        ≤ Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + connRedundant M.red n (Fintype.card d) L := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hχ : (HiddenNorm.rms ε).Pos := hε
  have : Nonempty T := ⟨t⟩
  -- weights at which the solutions of `𝟏^⊤ Γ_L = 0` are the layer symmetries, and ends of rank `d`
  obtain ⟨w, g, hw⟩ := exists_finrank_sumMove_le M κ sym hn hε hεg hd t hfree hφ
  obtain ⟨E, D, hE, hD⟩ := exists_ends_dfu hIn hOut
  -- the rank is lower semicontinuous: one small `τ ≠ 0` at which it is at least that of the limit
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_finrank_comap_flatOf_le
    (mhcFamWith (T := T) M.S κ (.rms ε) εg) (smallMhc κ E w g D) (leftDir_dfu M κ)
    (limitMap_dfu M κ (.rms ε) εg E w g D)
    fun x η => tendsto_fderiv_mhcFamWith M κ hκ hχ hεg hn E w g D x
      (η.1, leftIncl M κ η.2.1, η.2.2)).and self_mem_nhdsWithin).exists
  -- Lemma 7 with `m = n`: these directions are given by an antisymmetric matrix and by a solution
  -- of `𝟏^⊤ Γ_L = 0`
  have hlim : Module.finrank ℝ
      (⨅ x, LinearMap.ker (limitMap_dfu M κ (.rms ε) εg E w g D x) : Submodule ℝ _)
      ≤ (Normalization.rms (ε (Fin.last L))).dim (Fintype.card d) + Module.finrank ℝ
        (layerSolutions (.rms (ε (Fin.last L))) fun u =>
          (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u ∘ₗ leftIncl M κ) :=
    finrank_ends_le (hχ (Fin.last L)) hE hD (Nat.cast_pos.2 (by omega : 0 < n))
      (fun u => (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u ∘ₗ leftIncl M κ)
      (fun _ η => sumMove_trueData_bounded M κ hκ hχ (fun h => by cases h) hεg hn w g
        (leftIncl M κ η)) _
      fun η hη x => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
  rw [layerSolutions_rms_dfu] at hlim
  have hdim : (Normalization.rms (ε (Fin.last L))).dim (Fintype.card d)
      = Fintype.card d * (Fintype.card d - 1) / 2 := rfl
  -- the other flat directions add at most the codimension of the directions that are left
  have h := finrank_le_comap_fd (flatOf (mhcFamWith (T := T) M.S κ (.rms ε) εg)
    (smallMhc κ E w g D τ)) (leftDir_dfu M κ τ) (leftDir_injective_dfu M κ hτ0)
    (finrank_leftDirs_dfu M κ hn hL)
  exact ⟨smallMhc κ E w g D τ, by omega⟩

/-- **mHC with a mixing map and the sum of the streams at the end:** at almost all weights the
functional dimension under pre-RMSNorm is the number of parameters minus `d (d - 1)/2`, minus the
layer symmetries, minus the number `connRedundant` of redundant connection parameters. -/
theorem ae_funDimOf_mhcFamWith (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hd : 1 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {φ : Fin L → Matrix d (Fin n × Fin n) ℝ} (hφ : M.Detects {1} εg φ)
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFamWith M.S κ (.rms ε) εg) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + connRedundant M.red n (Fintype.card d) L)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hF := fun x : Matrix T dIn ℝ =>
    analyticOnNhd_mhcFamWith (dOut := dOut) M κ hκ (χ := .rms ε) hε hεg x
  obtain ⟨θ₀, h0⟩ := exists_finrank_flatOf_mhcFamWith_le_dfu M κ sym hε hεg hn hL hd hIn hOut hsym
    t hfree hφ
  have h1 := funDimOf_add_finrank_flatOf (mhcFamWith M.S κ (.rms ε) εg) θ₀ fun x =>
    (hF x θ₀ (Set.mem_univ _)).differentiableAt
  -- the outputs are analytic in the weights, so the bound at `θ₀` holds for almost all weights
  filter_upwards [ae_funDimOf_mhcFamWith_le M κ sym hε hεg hn hL hIn hsym μ,
    ae_funDimOf_ge μ (mhcFamWith M.S κ (.rms ε) εg) hF θ₀] with θ h2 h3
  omega

/-! ### Gates at the end -/

/-- The directions of all parameters that are left, with gates at the end. At the gates at the end a
direction is given by its block sum, its block differences and its bias. -/
private abbrev LeftEndDirs_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (dIn dOut : Type) :
    Type :=
  Matrix dIn d ℝ × ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
    × (Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ))) × Matrix d dOut ℝ

omit [Fintype T] [DecidableEq T] in
/-- The space of these directions has finite dimension. -/
private instance finiteDimensional_leftEndDirs_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) :
    FiniteDimensional ℝ (LeftEndDirs_dfu M κ dIn dOut) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) := inferInstance
  have h2 : FiniteDimensional ℝ (Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ)) :=
    inferInstance
  have h3 := Module.Finite.prod (R := ℝ) (M := LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
    (N := Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ))
  exact Module.Finite.prod

omit [Fintype T] [DecidableEq T] in
/-- The space of the parameters with gates at the end has finite dimension. -/
private instance finiteDimensional_net_dfu (κ : Fin L → LayerSpec T d) :
    FiniteDimensional ℝ
      (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × (Fin L → GateIn n d)) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n d) := inferInstance
  have h3 : FiniteDimensional ℝ ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) :=
    Module.Finite.prod
  infer_instance

/-- **The rescaled directions that are left** with gates at the end, as directions of the
parameters. -/
private noncomputable def leftEndDir_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (τ : ℝ) :
    LeftEndDirs_dfu M κ dIn dOut →ₗ[ℝ]
      NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) :=
  stepEndDir κ n τ ∘ₗ LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap (LinearMap.prodMap (leftIncl M κ) LinearMap.id) LinearMap.id)

omit [Fintype T] [DecidableEq T] in
/-- The rescaling is injective on the directions that are left, for `τ ≠ 0`. -/
private theorem leftEndDir_injective_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (leftEndDir_dfu (dIn := dIn) (dOut := dOut) M κ τ) :=
  (stepEndDir_injective κ hn hτ).comp (Function.injective_id.prodMap
    (((leftIncl_injective_dfu M κ).prodMap Function.injective_id).prodMap Function.injective_id))

/-- **At the end only the scale is missing:** the `d n` block sums, the `n (n - 1) d` block
differences and the `n` biases are all of the `n² d + n + 1` dimensions of the gates but one. -/
private theorem finrank_end_dfu (hn : 1 ≤ n) :
    Module.finrank ℝ (Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ)) + 1
      = Module.finrank ℝ (EndIn n d) := by
  have h1 : Module.finrank ℝ (blockDiffs n d (Fin n)) = n * (n - 1) * Fintype.card d :=
    finrank_ker_blockSum_fd hn
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, h1,
    Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self, Module.finrank_fin_fun,
    Fintype.card_prod, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

omit [Fintype T] [DecidableEq T] in
/-- **The directions that are left have the codimension `connRedundant + 1`** with a learned
end. -/
private theorem finrank_leftEndDirs_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    (hL : 1 ≤ L) :
    Module.finrank ℝ (LeftEndDirs_dfu M κ dIn dOut)
        + (connRedundant M.red n (Fintype.card d) L + 1)
      = Module.finrank ℝ
        (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) := by
  have h1 := finrank_mid_dfu M κ hn hL
  have h2 := finrank_end_dfu (d := d) hn
  -- the dimension of a product of four spaces
  have key : ∀ (A B C G : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] [AddCommGroup C] [Module ℝ C]
      [FiniteDimensional ℝ C] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G],
      Module.finrank ℝ (A × (B × C) × G) = Module.finrank ℝ A
        + (Module.finrank ℝ B + Module.finrank ℝ C + Module.finrank ℝ G) := by
    intros
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
  have h3 := key (Matrix dIn d ℝ) (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
    (Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ)) (Matrix d dOut ℝ)
  have h4 : Module.finrank ℝ
      (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) = _ :=
    key (Matrix dIn d ℝ) (LayerWts κ × (Fin L → GateIn n d)) (EndIn n d) (Matrix d dOut ℝ)
  rw [h3, h4]
  omega

omit [Fintype T] [DecidableEq T] [Fintype dIn] [Fintype dOut] in
/-- `gateEndExpr` is additive in all components of the direction together. -/
private theorem gateEndExpr_add_dfu (χ : Normalization) (εe : ℝ) (φ : Matrix d (Fin n) ℝ)
    (D : Matrix d dOut ℝ) (u p p' Λ Λ' : Matrix T d ℝ) (φd φd' : Matrix d (Fin n) ℝ)
    (βd βd' : Fin n → ℝ) (Dd Dd' : Matrix d dOut ℝ) :
    gateEndExpr χ εe φ D u (p + p') (Λ + Λ') (φd + φd') (βd + βd') (Dd + Dd')
      = gateEndExpr χ εe φ D u p Λ φd βd Dd + gateEndExpr χ εe φ D u p' Λ' φd' βd' Dd' := by
  simp only [gateEndExpr]
  rw [Matrix.mul_add (χ.map _), add_add_add_comm, ← Matrix.add_mul, ← map_add]
  refine congrArg₂ (· + ·) (congrArg (· * D)
    (congrArg (⇑(fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) _)) ?_)) rfl
  ext t j
  simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply, of_apply,
    mul_add, add_mul, Finset.sum_add_distrib]
  ring

omit [Fintype T] [DecidableEq T] [Fintype dIn] [Fintype dOut] in
/-- `gateEndExpr` is homogeneous in all components of the direction together. -/
private theorem gateEndExpr_smul_dfu (χ : Normalization) (εe : ℝ) (φ : Matrix d (Fin n) ℝ)
    (D : Matrix d dOut ℝ) (u p Λ : Matrix T d ℝ) (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ)
    (Dd : Matrix d dOut ℝ) (r : ℝ) :
    gateEndExpr χ εe φ D u (r • p) (r • Λ) (r • φd) (r • βd) (r • Dd)
      = r • gateEndExpr χ εe φ D u p Λ φd βd Dd := by
  simp only [gateEndExpr]
  rw [Matrix.mul_smul (χ.map _), smul_add]
  refine congrArg₂ (· + ·) ((congrArg (· * D) (Eq.trans
    (congrArg (⇑(fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) _)) ?_)
    (map_smul (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) _) r _))).trans
      (Matrix.smul_mul r _ D)) rfl
  ext t j
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
    of_apply, smul_eq_mul]
  rw [mul_add r, mul_add r]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_left_comm _ _ _) ?_) rfl
  rw [← mul_assoc r, Finset.mul_sum]
  exact congrArg (· * u t j) (Finset.sum_congr rfl fun i _ => by ring)

/-- **The part `Λ(u)` of the limit** as a linear map of the directions that are left. -/
private noncomputable def endPart_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (φ : Matrix d (Fin n) ℝ) (u : Matrix T d ℝ) :
    ((LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) × blockDiffs n d (Fin n)) →ₗ[ℝ]
      Matrix T d ℝ :=
  (trueData κ χ εg w g u).endMove M.S χ εg εe φ (endRow εe φ u) u
    ∘ₗ (leftIncl M κ).prodMap (blockDiffs n d (Fin n)).subtype

/-- **The limit of the rescaled derivatives** with gates at the end, as a linear map of the
directions that are left. -/
private noncomputable def limitEndMap_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (g : Fin L → GateBar n d) (φ : Matrix d (Fin n) ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    LeftEndDirs_dfu M κ dIn dOut →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := gateEndExpr (χ (Fin.last L)) εe φ D (x * E) (x * η.1)
    (endPart_dfu M κ χ εg εe w g φ (x * E) (η.2.1.1, η.2.1.2.2.1)) η.2.1.2.1 η.2.1.2.2.2 η.2.2
  map_add' η η' := by
    refine Eq.trans ?_ (gateEndExpr_add_dfu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    rw [← Matrix.mul_add, ← map_add]
    rfl
  map_smul' r η := by
    refine Eq.trans ?_ (gateEndExpr_smul_dfu _ _ _ _ _ _ _ _ _ _ _)
    rw [← Matrix.mul_smul, ← map_smul]
    rfl

/-- The block differences at the end are put next to the directions of the layers: the order of the
components in `finrank_gateEnds_le`. -/
private def reorder_dfu (A B C G H K : Type*) [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] [AddCommGroup G] [Module ℝ G] [AddCommGroup H]
    [Module ℝ H] [AddCommGroup K] [Module ℝ K] :
    (A × (B × (C × G × H)) × K) ≃ₗ[ℝ] (A × ((B × G) × (C × H)) × K) where
  toFun η := (η.1, ((η.2.1.1, η.2.1.2.2.1), (η.2.1.2.1, η.2.1.2.2.2)), η.2.2)
  invFun η := (η.1, (η.2.1.1.1, (η.2.1.2.1, η.2.1.1.2, η.2.1.2.2)), η.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Weights with few flat directions,** with gates at the end. -/
private theorem exists_finrank_flatOf_mhcEndFam_le_dfu (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (hn : 1 ≤ n) (hL : 1 ≤ L) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {C : Set (Fin n → ℝ)} (hC : (1 : Fin n → ℝ) ∈ C) {φ : Fin L → Matrix d (Fin n × Fin n) ℝ}
    (hφ : M.Detects C εg φ) :
    ∃ θ₀ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d),
      Module.finrank ℝ (flatOf (mhcEndFam (T := T) M.S κ (.rms ε) εg εe) θ₀)
        ≤ Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + (connRedundant M.red n (Fintype.card d) L + 1) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hχ : (HiddenNorm.rms ε).Pos := hε
  have : Nonempty T := ⟨t⟩
  -- weights at which the solutions of `Λ = 0` are the layer symmetries, and ends of rank `d`
  obtain ⟨w, g, f, r, hf, hr, hr', hw⟩ :=
    exists_finrank_endMove_le M κ sym hn hL hε hεg hεe (by omega) t hfree hC hφ
  obtain ⟨E, D, hE, hD⟩ := exists_ends_dfu hIn hOut
  -- the rank is lower semicontinuous: one small `τ ≠ 0` at which it is at least that of the limit
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_finrank_comap_flatOf_le
    (mhcEndFam (T := T) M.S κ (.rms ε) εg εe) (smallEnd κ E w g (endPoint f r) D)
    (leftEndDir_dfu M κ) (limitEndMap_dfu M κ (.rms ε) εg εe E w g (endPoint f r) D)
    fun x η => tendsto_fderiv_mhcEndFam M κ hκ hχ hεg hεe hn E w g (endPoint f r) D x
      (η.1, (leftIncl M κ η.2.1.1, η.2.1.2), η.2.2)).and self_mem_nhdsWithin).exists
  -- Lemma 15: these directions are given by an antisymmetric matrix and by a
  -- solution of `Λ = 0`
  let e := reorder_dfu (Matrix dIn d ℝ) (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ)
    (Matrix d (Fin n) ℝ) (blockDiffs n d (Fin n)) (Fin n → ℝ) (Matrix d dOut ℝ)
  have hlim := finrank_gateEnds_le (T := T) (hε (Fin.last L)) hεe hd hn hE hD hf hr hr'
    (endPart_dfu M κ (.rms ε) εg εe w g (endPoint f r))
    (fun m => endMove_trueData_bounded M κ hκ hχ (fun h => by cases h) hεg hεe hn w g
      (endPoint f r) (leftIncl M κ m.1, (m.2 : Matrix (Fin n × d) (Fin n) ℝ)))
    ((⨅ x, LinearMap.ker (limitEndMap_dfu M κ (.rms ε) εg εe E w g (endPoint f r) D x) :
      Submodule ℝ _).map (e : _ →ₗ[ℝ] _)) (by
        rintro _ ⟨η, hη, rfl⟩ x
        exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x))
  rw [LinearEquiv.finrank_map_eq] at hlim
  have hw' : Module.finrank ℝ (⨅ u, LinearMap.ker
      (endPart_dfu M κ (.rms ε) εg εe w g (endPoint f r) u) : Submodule ℝ _) ≤ ∑ ℓ, sym ℓ := hw
  -- the other flat directions add at most the codimension of the directions that are left
  have h := finrank_le_comap_fd (flatOf (mhcEndFam (T := T) M.S κ (.rms ε) εg εe)
    (smallEnd κ E w g (endPoint f r) D τ)) (leftEndDir_dfu M κ τ)
    (leftEndDir_injective_dfu M κ hn hτ0) (finrank_leftEndDirs_dfu M κ hn hL)
  exact ⟨smallEnd κ E w g (endPoint f r) D τ, by omega⟩

/-- **mHC with a mixing map and gates at the end:** one more parameter is redundant, the scale `α`
of the gates at the end. -/
theorem ae_funDimOf_mhcEndFam (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hεe : 0 < εe) (hn : 1 ≤ n) (hL : 1 ≤ L) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    {C : Set (Fin n → ℝ)} (hC : (1 : Fin n → ℝ) ∈ C) {φ : Fin L → Matrix d (Fin n × Fin n) ℝ}
    (hφ : M.Detects C εg φ)
    (μ : Measure (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam M.S κ (.rms ε) εg εe) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + (connRedundant M.red n (Fintype.card d) L + 1))
      = Module.finrank ℝ
        (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hF := fun x : Matrix T dIn ℝ =>
    analyticOnNhd_mhcEndFam (dOut := dOut) M κ hκ (χ := .rms ε) hε hεg hεe x
  obtain ⟨θ₀, h0⟩ := exists_finrank_flatOf_mhcEndFam_le_dfu M κ sym hε hεg hεe hn hL hd hIn hOut
    hsym t hfree hC hφ
  have h1 := funDimOf_add_finrank_flatOf (mhcEndFam M.S κ (.rms ε) εg εe) θ₀ fun x =>
    (hF x θ₀ (Set.mem_univ _)).differentiableAt
  -- the outputs are analytic in the weights, so the bound at `θ₀` holds for almost all weights
  filter_upwards [ae_funDimOf_mhcEndFam_le M κ sym hε hεg hεe hn hL hIn hsym μ,
    ae_funDimOf_ge μ (mhcEndFam M.S κ (.rms ε) εg εe) hF θ₀] with θ h2 h3
  omega

end HyperLatent
