import HyperLatent.Manifold.FirstOrder
import SkipsLean.Depth.SuffixRMS
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# mHC with small writes (Theorem 5, the step "Small writes")

Paper, Appendix D, proof of Theorem 5: "Replace every write by `τ` times itself. […] we write the
components of a direction in `𝓟` as `τ⁻¹` times new ones at `φ̄^pre`, `φ̄^post`, `β^pre`, `β^post`
and at the weights of the layers but the writes, `τ⁻²` times new ones at `ψ^pre`, `ψ^post`,
`φ̄^res`, `β^res`, `τ⁻³` times new ones at `ψ^res`, and leave those at `E`, `D` and the writes
unchanged. […] As `τ → 0`, the derivative of the output converges to the expression of Lemma 7 with
`m = n` and `Ψ = ∑_k Ψ_k` […]. The map `Ψ` is bounded".

* `smallMhc`: the parameters with the writes `τ W_write`; `smallMhcDir`: the rescaled direction.
* `tendsto_fderiv_mhcFam`: the limit.
* `psi_trueData_bounded`: `Ψ` is bounded under pre-RMSNorm.

Every RMSNorm has its own constant: the layer `k` reads through `χ k.castSucc`, the readout through
`χ (Fin.last L)`, and the gates of the layer `k` use `εg k`.

**The limit without negative powers of `τ`.** For `τ ≠ 0` the parameters moved by `τ² σ` times the
rescaled direction give the hidden states `𝟏 u + τ δ_ℓ(τ, σ)` with `u = x (E + τ² σ Ė)`. Here `δ_ℓ`
follows a recursion that also makes sense at `τ = 0` and is analytic in `(τ, σ)` (`rescState`). The
sum of the streams after the last layer is `n u + τ ∑_k K_k(τ, σ)` with `K_k = b̄_k ⊙ 𝓛_k(…)`
(`rescTerm`), and `K_k(0, σ)` does not depend on `σ`. So `τ⁻¹ ∂_σ K_k(τ, 0)` converges to the mixed
derivative `∂_σ ∂_τ K_k(0, 0)` (`tendsto_mixed_mhl`). There all streams are `u`, `δ_ℓ = Δ_ℓ` and
`∂_σ δ_ℓ = Γ_ℓ`, and the mixed derivative is `Ψ_k`.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- The parameters of an mHC network with the writes `τ W_write^ℓ` and the connection parameters
`gatePoint (g ℓ)`. -/
noncomputable def smallMhc (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (g : Fin L → GateBar n d) (D : Matrix d dOut ℝ) (τ : ℝ) :
    NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) :=
  (E, (fun ℓ => ((w ℓ).1, τ • (w ℓ).2), fun ℓ => gatePoint (g ℓ)), D)

/-- **The rescaled direction at the connection parameters of a layer:** `τ⁻¹` at the block sums and
the biases of the read and write gates, `τ⁻²` at their block differences and at the block sums and
the biases of the mixing matrix, `τ⁻³` at the block differences of `φ^res`. -/
noncomputable def smallGateDir (n : ℕ) (d : Type) [Fintype d] (τ : ℝ) :
    GateIn n d →ₗ[ℝ] GateIn n d where
  toFun ζ := ((τ⁻¹ • blockConst n (blockSum ζ.1.1) + (τ⁻¹) ^ 2 • blockDiff ζ.1.1,
      τ⁻¹ • ζ.1.2.1, ζ.1.2.2),
    (τ⁻¹ • blockConst n (blockSum ζ.2.1.1) + (τ⁻¹) ^ 2 • blockDiff ζ.2.1.1,
      τ⁻¹ • ζ.2.1.2.1, ζ.2.1.2.2),
    ((τ⁻¹) ^ 2 • blockConst n (blockSum ζ.2.2.1) + (τ⁻¹) ^ 3 • blockDiff ζ.2.2.1,
      (τ⁻¹) ^ 2 • ζ.2.2.2.1, ζ.2.2.2.2))
  map_add' ζ ζ' := by
    simp only [Prod.fst_add, Prod.snd_add, blockSum_add, blockDiff_add, blockConst_add, smul_add,
      Prod.mk_add_mk, add_add_add_comm]
  map_smul' r ζ := by
    simp only [Prod.smul_fst, Prod.smul_snd, blockSum_smul, blockDiff_smul, blockConst_smul,
      smul_add, Prod.smul_mk, RingHom.id_apply, smul_comm r]

omit [Fintype d] in
/-- A matrix `φ` is determined by `r • φ̄ / n + r' • ψ`, for `r, r' ≠ 0`. -/
private theorem blocks_injective_mhl {c : Type} {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0)
    {φ φ' : Matrix (Fin n × d) c ℝ}
    (h : r • blockConst n (blockSum φ) + r' • blockDiff φ
      = r • blockConst n (blockSum φ') + r' • blockDiff φ') : φ = φ' := by
  -- the sums of the blocks: the block differences add up to zero
  have h1 : ∀ (φ : Matrix (Fin n × d) c ℝ) (j : d) (e : c),
      ∑ i, (r • blockConst n (blockSum φ) + r' • blockDiff φ) (i, j) e = r * blockSum φ j e := by
    intro φ j e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, blockSum, of_apply, mul_zero]
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have h2 : ∑ i, φ (i, j) e = blockSum φ j e := rfl
      simp only [Matrix.add_apply, Matrix.smul_apply, blockDiff, Matrix.sub_apply, blockConst,
        of_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2,
        mul_div_cancel₀ _ hn', sub_self, mul_zero, add_zero]
  have hS : blockSum φ = blockSum φ' := by
    ext j e
    refine mul_left_cancel₀ hr ?_
    rw [← h1 φ, ← h1 φ', h]
  -- then the block differences
  rw [hS, add_right_inj] at h
  have hD : blockDiff φ = blockDiff φ' := smul_right_injective _ hr' h
  rw [blockDiff, blockDiff, hS] at hD
  exact sub_left_injective hD

/-- For `τ ≠ 0` the rescaling is injective. -/
theorem smallGateDir_injective (n : ℕ) (d : Type) [Fintype d] {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (smallGateDir n d τ) := by
  have h1 : τ⁻¹ ≠ 0 := inv_ne_zero hτ
  have h2 : (τ⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  have h3 : (τ⁻¹) ^ 3 ≠ 0 := pow_ne_zero 3 h1
  intro ζ ζ' h
  exact Prod.ext
    (Prod.ext (blocks_injective_mhl h1 h2 (congrArg (fun ζ => ζ.1.1) h))
      (Prod.ext (smul_right_injective _ h1 (congrArg (fun ζ => ζ.1.2.1) h))
        (congrArg (fun ζ => ζ.1.2.2) h)))
    (Prod.ext
      (Prod.ext (blocks_injective_mhl h1 h2 (congrArg (fun ζ => ζ.2.1.1) h))
        (Prod.ext (smul_right_injective _ h1 (congrArg (fun ζ => ζ.2.1.2.1) h))
          (congrArg (fun ζ => ζ.2.1.2.2) h)))
      (Prod.ext (blocks_injective_mhl h2 h3 (congrArg (fun ζ => ζ.2.2.1) h))
        (Prod.ext (smul_right_injective _ h2 (congrArg (fun ζ => ζ.2.2.2.1) h))
          (congrArg (fun ζ => ζ.2.2.2.2) h))))

/-- **The rescaled direction** of all parameters: the components at the inner weights of the layers
are multiplied by `τ⁻¹`, those at the connection parameters as in `smallGateDir`, and those at `E`,
`D` and the writes stay. -/
noncomputable def smallMhcDir (κ : Fin L → LayerSpec T d) (n : ℕ) (τ : ℝ) :
    (Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d)) × Matrix d dOut ℝ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) where
  toFun η := (η.1, (fun ℓ => (τ⁻¹ • (η.2.1.1 ℓ).1, (η.2.1.1 ℓ).2),
    fun ℓ => smallGateDir n d τ (η.2.1.2 ℓ)), η.2.2)
  map_add' η η' := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) rfl)
    · exact smul_add _ _ _
    · exact (smallGateDir n d τ).map_add _ _
  map_smul' r η := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) rfl)
    · exact smul_comm _ _ _
    · exact (smallGateDir n d τ).map_smul _ _

omit [Fintype T] in
/-- For `τ ≠ 0` the rescaling of all directions is injective. -/
theorem smallMhcDir_injective (κ : Fin L → LayerSpec T d) (n : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (smallMhcDir (dIn := dIn) (dOut := dOut) κ n τ) := by
  rintro ⟨E, ⟨w, ζ⟩, D⟩ ⟨E', ⟨w', ζ'⟩, D'⟩ h
  have hE : E = E' := congrArg Prod.fst h
  have hD : D = D' := congrArg (fun p => p.2.2) h
  have hw : ∀ ℓ, (τ⁻¹ • (w ℓ).1, (w ℓ).2) = (τ⁻¹ • (w' ℓ).1, (w' ℓ).2) :=
    fun ℓ => congrFun (congrArg (fun p => p.2.1.1) h) ℓ
  have hζ : ∀ ℓ, smallGateDir n d τ (ζ ℓ) = smallGateDir n d τ (ζ' ℓ) :=
    fun ℓ => congrFun (congrArg (fun p => p.2.1.2) h) ℓ
  have hw' : w = w' := funext fun ℓ => Prod.ext
    (smul_right_injective _ (inv_ne_zero hτ) (Prod.ext_iff.1 (hw ℓ)).1) (Prod.ext_iff.1 (hw ℓ)).2
  have hζ' : ζ = ζ' := funext fun ℓ => smallGateDir_injective n d hτ (hζ ℓ)
  rw [hE, hD, hw', hζ']

/-! ### Analytic dependence on parameters, entry by entry -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A matrix-valued map is analytic if its entries are. -/
private theorem analytic_of_entries_mhl {l m : Type*} [Fintype l] [Fintype m]
    {f : P → Matrix l m ℝ} (h : ∀ i j, AnalyticOnNhd ℝ (fun p => f p i j) Set.univ) :
    AnalyticOnNhd ℝ f Set.univ :=
  AnalyticOnNhd.pi fun i => AnalyticOnNhd.pi fun j => h i j

/-- The entries of an analytic matrix-valued map are analytic. -/
private theorem analytic_entry_mhl {l m : Type*} [Fintype l] [Fintype m]
    {f : P → Matrix l m ℝ} (h : AnalyticOnNhd ℝ f Set.univ) (i : l) (j : m) :
    AnalyticOnNhd ℝ (fun p => f p i j) Set.univ :=
  analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 h i) j

/-- A normalization with a positive constant is real-analytic. -/
private theorem analytic_map_mhl {χ : Normalization} (hχ : χ.Pos) :
    AnalyticOnNhd ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) Set.univ := by
  cases χ with
  | none => exact analyticOnNhd_id
  | rms ε => exact Skips.analyticOnNhd_rmsNorm hχ

/-- `√` is analytic at a positive number, where it agrees with `x ↦ exp (log x / 2)`. -/
private theorem analyticAt_sqrt_mhl {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

omit [Fintype T] in
/-- `ς(u_t) = ‖u_t‖² / d + ε > 0`. -/
private theorem sigma_pos_mhl {ε : ℝ} (hε : 0 < ε) (u : Matrix T d ℝ) (t : T) :
    0 < (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε := by
  have h : 0 ≤ (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (u t j)) (Nat.cast_nonneg _)
  linarith

omit [Fintype T] in
/-- The factor `ς(u_t)^{-1/2}` depends analytically on parameters. -/
private theorem analytic_rmsFactor_mhl {ε : ℝ} (hε : 0 < ε) {u : P → Matrix T d ℝ} {t : T}
    (hu : ∀ j, AnalyticOnNhd ℝ (fun p => u p t j) Set.univ) :
    AnalyticOnNhd ℝ (fun p => rmsFactor ε (u p) t) Set.univ := by
  intro p hp
  have h1 : AnalyticAt ℝ (fun p => (u p t ⬝ᵥ u p t) / (Fintype.card d : ℝ) + ε) p :=
    (((Finset.analyticOnNhd_fun_sum _ fun j _ => (hu j).mul (hu j)) p hp).div_const).add
      analyticAt_const
  have h2 := sigma_pos_mhl hε (u p) t
  exact ((analyticAt_sqrt_mhl h2).comp
    (f := fun p => (u p t ⬝ᵥ u p t) / (Fintype.card d : ℝ) + ε) h1).inv (Real.sqrt_pos.2 h2).ne'

omit [Fintype T] in
/-- The numbers `(ĥ φ)_t` of a gate depend analytically on parameters. -/
private theorem analytic_gate_mhl {c : Type} {εg : ℝ} (hεg : 0 < εg)
    {h : P → Fin n → Matrix T d ℝ} (hh : ∀ i t j, AnalyticOnNhd ℝ (fun p => h p i t j) Set.univ)
    {φ : P → Matrix (Fin n × d) c ℝ}
    (hφ : ∀ q e, AnalyticOnNhd ℝ (fun p => φ p q e) Set.univ) (t : T) (e : c) :
    AnalyticOnNhd ℝ (fun p => (gateState εg (h p) * φ p) t e) Set.univ := by
  have h1 : ∀ q, AnalyticOnNhd ℝ (fun p => gateState εg (h p) t q) Set.univ := fun q =>
    (analytic_rmsFactor_mhl hεg (u := fun p => stackRows (h p)) fun q => hh q.1 t q.2).mul
      (hh q.1 t q.2)
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun q _ => (h1 q).mul (hφ q e)

omit [Fintype T] [Fintype d] in
/-- A step `A h + b o` depends analytically on parameters. -/
private theorem analytic_step_mhl {c : P → Connections T n}
    (hA : ∀ t i m, AnalyticOnNhd ℝ (fun p => (c p).A t i m) Set.univ)
    (hb : ∀ t i, AnalyticOnNhd ℝ (fun p => (c p).b t i) Set.univ)
    {h : P → Fin n → Matrix T d ℝ} (hh : ∀ i t j, AnalyticOnNhd ℝ (fun p => h p i t j) Set.univ)
    {o : P → Matrix T d ℝ} (ho : ∀ t j, AnalyticOnNhd ℝ (fun p => o p t j) Set.univ)
    (i : Fin n) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => (c p).step (h p) (o p) i t j) Set.univ :=
  (Finset.analyticOnNhd_fun_sum _ fun m _ => (hA t i m).mul (hh m t j)).add
    ((hb t i).mul (ho t j))

/-- What a layer writes depends analytically on parameters. -/
private theorem analytic_out_mhl {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    {χ : Normalization} (hχ : χ.Pos) {q : P → s.Wt} (hq : AnalyticOnNhd ℝ q Set.univ)
    {c : P → Connections T n} (ha : ∀ t i, AnalyticOnNhd ℝ (fun p => (c p).a t i) Set.univ)
    {h : P → Fin n → Matrix T d ℝ} (hh : ∀ i t j, AnalyticOnNhd ℝ (fun p => h p i t j) Set.univ)
    (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => s.out (q p) (χ.map ((c p).read (h p))) t j) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p => (c p).read (h p)) Set.univ :=
    analytic_of_entries_mhl fun t j => by
      show AnalyticOnNhd ℝ (fun p => ∑ i, (c p).a t i * h p i t j) Set.univ
      exact Finset.analyticOnNhd_fun_sum _ fun i _ => (ha t i).mul (hh i t j)
  have h2 := (analytic_map_mhl hχ).comp h1 (Set.mapsTo_univ _ _)
  have h3 := hs.comp (hq.prod h2) (Set.mapsTo_univ _ _)
  exact analytic_entry_mhl h3 t j

/-- The matrix `𝒮(Ω)` depends analytically on parameters. -/
private theorem analytic_sinkhorn_mhl {Ω : P → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ r m, AnalyticOnNhd ℝ (fun p => Ω p r m) Set.univ) (r m : Fin n) :
    AnalyticOnNhd ℝ (fun p => sinkhorn (Ω p) r m) Set.univ :=
  analytic_entry_mhl (analyticOnNhd_sinkhorn.comp (analytic_of_entries_mhl h)
    (Set.mapsTo_univ _ _)) r m

end Analytic

/-- **The outputs of an mHC network are analytic in its parameters,** for analytic layers and
positive constants of all normalizations. -/
theorem analyticOnNhd_mhcFam (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (n : ℕ)
    (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) =>
      mhcFam κ χ εg n θ x) Set.univ := by
  set Θ := NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) with hΘ
  -- the components of the parameters
  have hE : AnalyticOnNhd ℝ (fun θ : Θ => θ.1) Set.univ := analyticOnNhd_fst
  have hD : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.2) Set.univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hmid : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1) Set.univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1.1 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analyticOnNhd_fst.comp hmid (Set.mapsTo_univ _ _)) ℓ
  have hg : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1.2 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analyticOnNhd_snd.comp hmid (Set.mapsTo_univ _ _)) ℓ
  have hfst : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] {f : Θ → F × G}, AnalyticOnNhd ℝ f Set.univ →
      AnalyticOnNhd ℝ (fun θ => (f θ).1) Set.univ := fun hf =>
    analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)
  have hsnd : ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] {f : Θ → F × G}, AnalyticOnNhd ℝ f Set.univ →
      AnalyticOnNhd ℝ (fun θ => (f θ).2) Set.univ := fun hf =>
    analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)
  -- the hidden states, by induction over the layers
  have hh : ∀ (ℓ : Fin (L + 1)) i t j, AnalyticOnNhd ℝ (fun θ : Θ =>
      streamHidden (lyr κ θ.2.1.1) χ.map (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1)
        ℓ i t j) Set.univ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      intro i t j
      exact analytic_entry_mhl (Skips.analyticOnNhd_matrix_mul (analyticOnNhd_const (v := x)) hE)
        t j
    | succ ℓ ih =>
      intro i t j
      simp only [streamHidden_succ]
      have ha : ∀ t i, AnalyticOnNhd ℝ (fun θ : Θ => (mhcConn (εg ℓ) (θ.2.1.2 ℓ)
          (streamHidden (lyr κ θ.2.1.1) χ.map (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1)
            ℓ.castSucc)).a t i) Set.univ := fun t i =>
        (((hsnd (hsnd (hfst (hg ℓ)))).mul (analytic_gate_mhl (hεg ℓ) ih
          (fun q e => analytic_entry_mhl (hfst (hfst (hg ℓ))) q e) t i)).add
          (analyticOnNhd_pi_iff.1 (hfst (hsnd (hfst (hg ℓ)))) i)).sigmoid
      refine analytic_step_mhl (fun t r m => analytic_sinkhorn_mhl (fun r m => ?_) r m)
        (fun t i => ?_) ih (analytic_out_mhl (hκ ℓ) (hχ ℓ.castSucc) (hw ℓ) ha ih) i t j
      · exact ((hsnd (hsnd (hsnd (hsnd (hg ℓ))))).mul (analytic_gate_mhl (hεg ℓ) ih
          (fun q e => analytic_entry_mhl (hfst (hsnd (hsnd (hg ℓ)))) q e) t (r, m))).add
          (analytic_entry_mhl (hfst (hsnd (hsnd (hsnd (hg ℓ))))) r m)
      · exact analyticOnNhd_const.mul (((hsnd (hsnd (hfst (hsnd (hg ℓ))))).mul
          (analytic_gate_mhl (hεg ℓ) ih
          (fun q e => analytic_entry_mhl (hfst (hfst (hsnd (hg ℓ)))) q e) t i)).add
          (analyticOnNhd_pi_iff.1 (hfst (hsnd (hfst (hsnd (hg ℓ))))) i)).sigmoid
  -- the sum of the streams, the normalization of the readout and the readout
  have hs : AnalyticOnNhd ℝ (fun θ : Θ => ∑ i, streamHidden (lyr κ θ.2.1.1) χ.map
      (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1) (Fin.last L) i) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => analytic_of_entries_mhl (hh _ i)
  exact Skips.analyticOnNhd_matrix_mul ((analytic_map_mhl (hχ (Fin.last L))).comp hs
    (Set.mapsTo_univ _ _)) hD

/-! ### The gates at equal streams -/

section Blocks

variable {c : Type}

omit [Fintype T] in
/-- The entries of `ĥ`: the streams divided by the root mean square of all of them. -/
private theorem gateState_apply_mhl (εg : ℝ) (h : Fin n → Matrix T d ℝ) (t : T) (q : Fin n × d) :
    gateState εg h t q = rmsFactor εg (stackRows h) t * h q.1 t q.2 := rfl

omit [Fintype T] in
/-- The row `(h φ)_t`, as a sum over the streams. -/
private theorem stackRows_mul_mhl (h : Fin n → Matrix T d ℝ) (φ : Matrix (Fin n × d) c ℝ) (t : T)
    (e : c) : (stackRows h * φ) t e = ∑ i, ∑ j, h i t j * φ (i, j) e := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

omit [Fintype T] in
/-- `ĥ φ` is `h φ`, divided by the root mean square. -/
private theorem gateState_mul_mhl (εg : ℝ) (h : Fin n → Matrix T d ℝ) (φ : Matrix (Fin n × d) c ℝ)
    (t : T) (e : c) :
    (gateState εg h * φ) t e = rmsFactor εg (stackRows h) t * (stackRows h * φ) t e := by
  simp only [Matrix.mul_apply, gateState_apply_mhl, Finset.mul_sum, mul_assoc]
  rfl

omit [Fintype d] in
/-- The block differences add up to zero. -/
private theorem sum_blockDiff_mhl (φ : Matrix (Fin n × d) c ℝ) (j : d) (e : c) :
    ∑ i, blockDiff φ (i, j) e = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have h2 : ∑ i, φ (i, j) e = blockSum φ j e := rfl
    simp only [blockDiff, Matrix.sub_apply, blockConst, of_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2,
      mul_div_cancel₀ _ hn', sub_self]

omit [Fintype T] in
/-- Equal streams do not see the block differences: only `δ` acts in the state `𝟏 u + τ δ`. -/
private theorem stackRows_mul_blockDiff_mhl (u : Matrix T d ℝ) (τ : ℝ) (δ : Fin n → Matrix T d ℝ)
    (φ : Matrix (Fin n × d) c ℝ) (t : T) (e : c) :
    (stackRows (fun i => u + τ • δ i) * blockDiff φ) t e
      = τ * (stackRows δ * blockDiff φ) t e := by
  have h1 : ∑ i : Fin n, ∑ j, u t j * blockDiff φ (i, j) e = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_blockDiff_mhl, mul_zero, Finset.sum_const_zero]
  simp only [stackRows_mul_mhl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, h1, zero_add, Finset.mul_sum, mul_assoc]

omit [Fintype T] in
/-- On a matrix with equal blocks only the sum of the streams acts. -/
private theorem stackRows_mul_blockConst_mhl (h : Fin n → Matrix T d ℝ) (φ : Matrix d c ℝ) (t : T)
    (e : c) : (stackRows h * blockConst n φ) t e = ∑ j, (∑ i, h i t j) * (φ j e / n) := by
  rw [stackRows_mul_mhl, Finset.sum_comm]
  simp only [Finset.sum_mul, blockConst, of_apply]

omit [Fintype T] in
/-- For `n` equal streams, `ς` is the one of a stream. -/
private theorem rmsFactor_stackRows_mhl (hn : 1 ≤ n) (εg : ℝ) (u : Matrix T d ℝ) (t : T) :
    rmsFactor εg (stackRows fun _ : Fin n => u) t = rmsFactor εg u t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : stackRows (fun _ : Fin n => u) t ⬝ᵥ stackRows (fun _ : Fin n => u) t
      = n * (u t ⬝ᵥ u t) := by
    simp only [dotProduct, stackRows, of_apply, Fintype.sum_prod_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [rmsFactor, rmsFactor, h1, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_div_mul_left _ _ hn']

omit [Fintype T] in
/-- For `n` equal streams `u`, `ĥ (φ̄ / n, …, φ̄ / n) = û φ̄`. -/
private theorem gateState_mul_blockConst_mhl (hn : 1 ≤ n) (εg : ℝ) (u : Matrix T d ℝ)
    (φ : Matrix d c ℝ) (t : T) (e : c) :
    (gateState εg (fun _ : Fin n => u) * blockConst n φ) t e = (Skips.rmsNorm εg u * φ) t e := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [gateState_mul_mhl, rmsFactor_stackRows_mhl hn, stackRows_mul_blockConst_mhl, Matrix.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Skips.rmsNorm εg u t j = rmsFactor εg u t * u t j := rfl
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [Fintype T] in
/-- For equal streams `u`, `ĥ ψ = 0`. -/
private theorem gateState_mul_blockDiff_mhl (εg : ℝ) (u : Matrix T d ℝ)
    (φ : Matrix (Fin n × d) c ℝ) (t : T) (e : c) :
    (gateState εg (fun _ : Fin n => u) * blockDiff φ) t e = 0 := by
  have h1 := stackRows_mul_blockDiff_mhl u 0 (fun _ => 0) φ t e
  simp only [zero_smul, add_zero, zero_mul] at h1
  rw [gateState_mul_mhl, h1, mul_zero]

/-- The derivative of `ĥ` at `n` equal streams `u`, along the change `v` of the streams. -/
private noncomputable def stateDir (εg : ℝ) (u : Matrix T d ℝ) (v : Fin n → Matrix T d ℝ) :
    Matrix T (Fin n × d) ℝ :=
  fderiv ℝ (Skips.rmsNorm εg) (stackRows fun _ : Fin n => u) (stackRows v)

/-- The derivative of `ĥ` in the formula of RMSNorm: the change `v`, and a multiple of `𝟏 u` with
the factor `⟨u, ∑_i v_i⟩`. -/
private theorem stateDir_apply_mhl (hn : 1 ≤ n) {εg : ℝ} (hεg : 0 < εg) (u : Matrix T d ℝ)
    (v : Fin n → Matrix T d ℝ) (t : T) (q : Fin n × d) :
    stateDir εg u v t q = rmsFactor εg u t * v q.1 t q.2
      - ((∑ j, u t j * ∑ i, v i t j) / (Fintype.card (Fin n × d) : ℝ) * rmsFactor εg u t ^ 3)
        * u t q.2 := by
  classical
  have h2 : stackRows (fun _ : Fin n => u) t ⬝ᵥ stackRows v t = ∑ j, u t j * ∑ i, v i t j := by
    simp only [dotProduct, stackRows, of_apply, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_comm
  have h1 := congrFun (congrFun (Skips.fderiv_rmsNorm_apply hεg (stackRows fun _ : Fin n => u)
    (stackRows v)) t) q
  rw [← rmsFactor_stackRows_mhl hn, ← h2]
  exact h1

/-- Changes of the streams that add up to zero do not act through equal blocks: "`vec(𝟏 u)` is
orthogonal to `vec(Γ_ℓ)`, the norm of `vec(h_ℓ)` does not move to this order". -/
private theorem stateDir_mul_blockConst_mhl (hn : 1 ≤ n) {εg : ℝ} (hεg : 0 < εg)
    (u : Matrix T d ℝ) {v : Fin n → Matrix T d ℝ} (hv : ∀ t j, ∑ i, v i t j = 0)
    (φ : Matrix d c ℝ) (t : T) (e : c) : (stateDir εg u v * blockConst n φ) t e = 0 := by
  have h1 : ∀ q, stateDir εg u v t q = rmsFactor εg u t * v q.1 t q.2 := fun q => by
    simp only [stateDir_apply_mhl hn hεg, hv, mul_zero, Finset.sum_const_zero, zero_div, zero_mul,
      sub_zero]
  have h2 := stackRows_mul_blockConst_mhl v φ t e
  simp only [hv, zero_mul, Finset.sum_const_zero] at h2
  rw [Matrix.mul_apply] at h2 ⊢
  simp only [h1, mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ h2

/-- On block differences only the change `v` itself acts. -/
private theorem stateDir_mul_blockDiff_mhl (hn : 1 ≤ n) {εg : ℝ} (hεg : 0 < εg)
    (u : Matrix T d ℝ) (v : Fin n → Matrix T d ℝ) (φ : Matrix (Fin n × d) c ℝ) (t : T) (e : c) :
    (stateDir εg u v * blockDiff φ) t e
      = rmsFactor εg u t * (stackRows v * blockDiff φ) t e := by
  have h1 := stackRows_mul_blockDiff_mhl u 0 (fun _ => 0) φ t e
  simp only [zero_smul, add_zero, zero_mul, Matrix.mul_apply] at h1
  simp only [Matrix.mul_apply, stateDir_apply_mhl hn hεg, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  have h2 : ∑ q : Fin n × d, u t q.2 * blockDiff φ q e = 0 := h1
  rw [h2, mul_zero, mul_zero, sub_zero]
  rfl

end Blocks

/-! ### The network in the variables `τ` and `σ` -/

/-- The numbers of a read or write gate in the variables `τ` and `σ`, at the streams `u + τ δ_i`,
when `τ² σ` times the rescaled direction is added to the parameters. -/
private noncomputable def gateVal (εg : ℝ) {c : Type} (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) (p : ℝ × ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) : ℝ :=
  (1 + p.1 ^ 2 * p.2 * αd) * (gateState εg (fun i => u + p.1 • δ i)
      * (blockConst n φ + ((p.1 * p.2) • blockConst n (blockSum φd) + p.2 • blockDiff φd))) t e
    + p.1 * p.2 * βd e

/-- The logits in the variables `τ` and `σ`. The block differences would have the factor `τ⁻¹ σ`,
and they see `τ δ`, so no negative power of `τ` is left. -/
private noncomputable def logitVal (εg : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ)
    (φd : Matrix (Fin n × d) (Fin n × Fin n) ℝ) (βd : Matrix (Fin n) (Fin n) ℝ) (αd : ℝ)
    (p : ℝ × ℝ) (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => (1 + p.1 ^ 2 * p.2 * αd) * ((gateState εg (fun i => u + p.1 • δ i)
        * (blockConst n φ + p.2 • blockConst n (blockSum φd))) t (r, m)
      + p.2 * (rmsFactor εg (stackRows fun i => u + p.1 • δ i) t
        * (stackRows δ * blockDiff φd) t (r, m)))
    + p.2 * βd r m

/-- The connections of a layer in the variables `τ` and `σ`. -/
private noncomputable def rescConn (εg : ℝ) (g : GateBar n d) (ζ : GateIn n d) (p : ℝ × ℝ)
    (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) : Connections T n where
  a t i := Real.sigmoid (gateVal εg g.1 ζ.1.1 ζ.1.2.1 ζ.1.2.2 p u δ t i)
  A t := sinkhorn (logitVal εg g.2.2 ζ.2.2.1 ζ.2.2.2.1 ζ.2.2.2.2 p u δ t)
  b t i := 2 * Real.sigmoid (gateVal εg g.2.1 ζ.2.1.1 ζ.2.1.2.1 ζ.2.1.2.2 p u δ t i)

omit [Fintype T] in
/-- The numbers of a gate of the network are those of `gateVal`, for `τ ≠ 0`. -/
private theorem gate_eq_gateVal_mhl {c : Type} (εg : ℝ) (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) :
    (1 + τ ^ 2 * σ * αd) * (gateState εg (fun i => u + τ • δ i) * (blockConst n φ
        + (τ ^ 2 * σ) • (τ⁻¹ • blockConst n (blockSum φd) + (τ⁻¹) ^ 2 • blockDiff φd))) t e
      + (0 + τ ^ 2 * σ * (τ⁻¹ * βd e)) = gateVal εg φ φd βd αd (τ, σ) u δ t e := by
  have h1 : τ ^ 2 * σ * τ⁻¹ = τ * σ := by field_simp
  have h2 : τ ^ 2 * σ * (τ⁻¹) ^ 2 = σ := by field_simp
  rw [gateVal, smul_add, smul_smul, smul_smul, h1, h2, zero_add, ← mul_assoc, h1]

omit [Fintype T] in
/-- The logits of the network are those of `logitVal`, for `τ ≠ 0`. -/
private theorem logit_eq_logitVal_mhl (εg : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ)
    (φd : Matrix (Fin n × d) (Fin n × Fin n) ℝ) (βd : Matrix (Fin n) (Fin n) ℝ) (αd : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) (σ : ℝ) (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) :
    (Matrix.of fun r m => (1 + τ ^ 2 * σ * αd) * (gateState εg (fun i => u + τ • δ i)
        * (blockConst n φ + (τ ^ 2 * σ) • ((τ⁻¹) ^ 2 • blockConst n (blockSum φd)
          + (τ⁻¹) ^ 3 • blockDiff φd))) t (r, m)
      + (0 + τ ^ 2 * σ * ((τ⁻¹) ^ 2 * βd r m)))
      = logitVal εg φ φd βd αd (τ, σ) u δ t := by
  have h1 : τ ^ 2 * σ * (τ⁻¹) ^ 2 = σ := by field_simp
  have h2 : τ ^ 2 * σ * (τ⁻¹) ^ 3 = σ * τ⁻¹ := by field_simp
  ext r m
  -- the block differences see only `τ δ`
  have h3 : (gateState εg (fun i => u + τ • δ i) * ((σ * τ⁻¹) • blockDiff φd)) t (r, m)
      = σ * (rmsFactor εg (stackRows fun i => u + τ • δ i) t
        * (stackRows δ * blockDiff φd) t (r, m)) := by
    rw [Matrix.mul_smul, Matrix.smul_apply, gateState_mul_mhl, stackRows_mul_blockDiff_mhl,
      smul_eq_mul]
    field_simp
  rw [logitVal, of_apply, of_apply, smul_add, smul_smul, smul_smul, h1, h2, zero_add, ← mul_assoc,
    h1, ← add_assoc, Matrix.mul_add, Matrix.add_apply, h3]

omit [Fintype T] in
/-- **For `τ ≠ 0` the connections of the network,** at the parameters `gatePoint g` moved by `τ² σ`
times the rescaled direction and at the streams `u + τ δ_i`, are those of `rescConn`. -/
private theorem mhcConn_eq_rescConn_mhl (εg : ℝ) (g : GateBar n d) (ζ : GateIn n d) {τ : ℝ}
    (hτ : τ ≠ 0) (σ : ℝ) (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) :
    mhcConn εg (gatePoint g + (τ ^ 2 * σ) • smallGateDir n d τ ζ) (fun i => u + τ • δ i)
      = rescConn εg g ζ (τ, σ) u δ := by
  have ha := gate_eq_gateVal_mhl εg g.1 ζ.1.1 ζ.1.2.1 ζ.1.2.2 hτ σ u δ
  have hb := gate_eq_gateVal_mhl εg g.2.1 ζ.2.1.1 ζ.2.1.2.1 ζ.2.1.2.2 hτ σ u δ
  have hA := logit_eq_logitVal_mhl εg g.2.2 ζ.2.2.1 ζ.2.2.2.1 ζ.2.2.2.2 hτ σ u δ
  simp only [rescConn, ← ha, ← hb, ← hA]
  rfl

section Rescaled

variable (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d)
  (ζ : Fin L → GateIn n d)

/-- The first state `u = x (E + τ² σ Ė)`. -/
private def rescIn (p : ℝ × ℝ) : Matrix T d ℝ := x * (E + (p.1 ^ 2 * p.2) • Ed)

/-- The output of the layer `k` in the variables `τ` and `σ`, without the factor `τ` of its write,
when the streams are `u + τ δ_i`. It reads through its own normalization `χ k.castSucc`, and its
gates have the constant `εg k`. -/
private noncomputable def rescOut (p : ℝ × ℝ) (k : Fin L) (δ : Fin n → Matrix T d ℝ) :
    Matrix T d ℝ :=
  (κ k).out (w k + (p.1 * p.2) • wd k)
    ((χ k.castSucc).map ((rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p) δ).read
      fun i => rescIn x E Ed p + p.1 • δ i))

/-- **The rescaled hidden states** `δ_ℓ = (h_ℓ - 𝟏 u) / τ` in the variables `τ` and `σ`, by a
recursion without negative powers of `τ`. -/
private noncomputable def rescState (p : ℝ × ℝ) : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k δ => (rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p) δ).step δ
    (rescOut κ χ εg x E Ed w wd g ζ p k δ)

/-- What the layer `k` adds to the sum of the streams, divided by `τ`: `b̄_k ⊙ 𝓛_k(…)`. -/
private noncomputable def rescTerm (k : Fin L) (p : ℝ × ℝ) : Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, (rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p)
      (rescState κ χ εg x E Ed w wd g ζ p k.castSucc)).b t i)
    * rescOut κ χ εg x E Ed w wd g ζ p k (rescState κ χ εg x E Ed w wd g ζ p k.castSucc) t j

omit [Fintype T] in
/-- The recursion of the rescaled hidden states. -/
private theorem rescState_succ_mhl (p : ℝ × ℝ) (k : Fin L) :
    rescState κ χ εg x E Ed w wd g ζ p k.succ
      = (rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p)
          (rescState κ χ εg x E Ed w wd g ζ p k.castSucc)).step
        (rescState κ χ εg x E Ed w wd g ζ p k.castSucc)
        (rescOut κ χ εg x E Ed w wd g ζ p k (rescState κ χ εg x E Ed w wd g ζ p k.castSucc)) := by
  simp only [rescState, Fin.induction_succ]

omit [Fintype T] [Fintype d] in
/-- A doubly stochastic mixing keeps `𝟏 u`: "As `A_ℓ 𝟏 = 𝟏`, the hidden states are …". -/
private theorem step_add_smul_mhl {c : Connections T n} (hA : ∀ t i, ∑ m, c.A t i m = 1)
    (u : Matrix T d ℝ) (τ : ℝ) (δ : Fin n → Matrix T d ℝ) (o : Matrix T d ℝ) :
    c.step (fun i => u + τ • δ i) (τ • o) = fun i => u + τ • c.step δ o i := by
  funext i
  ext t j
  simp only [Connections.step, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hA, one_mul, Finset.mul_sum]
  simp only [mul_left_comm τ, add_assoc]

omit [Fintype T] in
/-- The rows of the mixing matrix of `rescConn` add up to one. -/
private theorem sum_rescConn_A_mhl (ε : ℝ) (g : GateBar n d) (ζ : GateIn n d)
    (p : ℝ × ℝ) (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) (i : Fin n) :
    ∑ m, (rescConn ε g ζ p u δ).A t i m = 1 :=
  sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem i

omit [Fintype T] in
/-- The columns of the mixing matrix of `rescConn` add up to one. -/
private theorem sum_col_rescConn_A_mhl (ε : ℝ) (g : GateBar n d) (ζ : GateIn n d)
    (p : ℝ × ℝ) (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) (m : Fin n) :
    ∑ i, (rescConn ε g ζ p u δ).A t i m = 1 :=
  sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem m

omit [Fintype T] in
/-- **For `τ ≠ 0` the hidden states of the network,** at the parameters moved by `τ² σ` times the
rescaled direction, are `u + τ δ_ℓ`. -/
private theorem streamHidden_eq_mhl {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (ℓ : Fin (L + 1)) :
    streamHidden (lyr κ fun ℓ => ((w ℓ).1, τ • (w ℓ).2)
          + (τ ^ 2 * σ) • ((τ⁻¹ • (wd ℓ).1, (wd ℓ).2) : (κ ℓ).Wt)) χ.map
        (fun ℓ h => mhcConn (εg ℓ) (gatePoint (g ℓ) + (τ ^ 2 * σ) • smallGateDir n d τ (ζ ℓ)) h)
        (rescIn x E Ed (τ, σ)) ℓ
      = fun i => rescIn x E Ed (τ, σ) + τ • rescState κ χ εg x E Ed w wd g ζ (τ, σ) ℓ i := by
  induction ℓ using Fin.induction with
  | zero =>
    funext i
    show rescIn x E Ed (τ, σ) = rescIn x E Ed (τ, σ) + τ • (0 : Matrix T d ℝ)
    rw [smul_zero, add_zero]
  | succ k ih =>
    -- the output of the layer has the factor `τ` of its write
    have h1 : τ ^ 2 * σ * τ⁻¹ = τ * σ := by field_simp
    have hout : ∀ v, lyr κ (fun ℓ => ((w ℓ).1, τ • (w ℓ).2)
          + (τ ^ 2 * σ) • ((τ⁻¹ • (wd ℓ).1, (wd ℓ).2) : (κ ℓ).Wt)) k v
        = τ • (κ k).out (w k + (τ * σ) • wd k) v := by
      intro v
      show (κ k).f ((w k).1 + (τ ^ 2 * σ) • τ⁻¹ • (wd k).1) v
          * (τ • (w k).2 + (τ ^ 2 * σ) • (wd k).2)
        = τ • ((κ k).f ((w k).1 + (τ * σ) • (wd k).1) v * ((w k).2 + (τ * σ) • (wd k).2))
      rw [smul_smul, h1, ← Matrix.mul_smul, smul_add, smul_smul, pow_two, mul_assoc]
    rw [streamHidden_succ, ih, hout, mhcConn_eq_rescConn_mhl (εg k) _ _ hτ,
      step_add_smul_mhl (sum_rescConn_A_mhl _ _ _ _ _ _), rescState_succ_mhl]
    rfl

omit [Fintype T] in
/-- "[…] the sum of the streams satisfies `𝟏^⊤ h_ℓ = 𝟏^⊤ h_{ℓ-1} + (𝟏^⊤ b_ℓ) τ 𝓛_ℓ(⋅)`." -/
private theorem sum_rescState_succ_mhl (p : ℝ × ℝ) (k : Fin L) :
    ∑ i, rescState κ χ εg x E Ed w wd g ζ p k.succ i
      = ∑ i, rescState κ χ εg x E Ed w wd g ζ p k.castSucc i
        + rescTerm κ χ εg x E Ed w wd g ζ k p := by
  ext t j
  rw [rescState_succ_mhl]
  simp only [Connections.step, rescTerm, Matrix.sum_apply, Matrix.add_apply, of_apply,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_col_rescConn_A_mhl, one_mul]

/-- A sequence that starts at zero is the sum of its steps. -/
private theorem last_eq_sum_mhl {G : Type*} [AddCommMonoid G] {L : ℕ} (f : Fin (L + 1) → G)
    (s : Fin L → G) (h0 : f 0 = 0) (h : ∀ k, f k.succ = f k.castSucc + s k) :
    f (Fin.last L) = ∑ k, s k := by
  induction L with
  | zero => rw [Fin.sum_univ_zero]; exact h0
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, ← ih (fun k => f k.castSucc) (fun k => s k.castSucc) h0
      fun k => h k.castSucc]
    exact h (Fin.last L)

omit [Fintype T] in
/-- The sum of the rescaled streams after the last layer. -/
private theorem sum_rescState_last_mhl (p : ℝ × ℝ) :
    ∑ i, rescState κ χ εg x E Ed w wd g ζ p (Fin.last L) i
      = ∑ k, rescTerm κ χ εg x E Ed w wd g ζ k p :=
  last_eq_sum_mhl (fun ℓ => ∑ i, rescState κ χ εg x E Ed w wd g ζ p ℓ i) _
    (Finset.sum_const_zero) (sum_rescState_succ_mhl κ χ εg x E Ed w wd g ζ p)

omit [Fintype T] in
/-- **The output of the network for `τ ≠ 0`,** at the parameters moved by `τ² σ` times the rescaled
direction. -/
private theorem mhcFam_eq_mhl (D Dd : Matrix d dOut ℝ) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) :
    mhcFam κ χ εg n (smallMhc κ E w g D τ
        + (τ ^ 2 * σ) • smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) x
      = (χ (Fin.last L)).map ((n : ℝ) • rescIn x E Ed (τ, σ)
          + τ • ∑ k, rescTerm κ χ εg x E Ed w wd g ζ k (τ, σ))
        * (D + (τ ^ 2 * σ) • Dd) := by
  have h1 := streamHidden_eq_mhl κ χ εg x E Ed w wd g ζ hτ σ (Fin.last L)
  have h2 : ∑ i, streamHidden (lyr κ fun ℓ => ((w ℓ).1, τ • (w ℓ).2)
          + (τ ^ 2 * σ) • ((τ⁻¹ • (wd ℓ).1, (wd ℓ).2) : (κ ℓ).Wt)) χ.map
        (fun ℓ h => mhcConn (εg ℓ) (gatePoint (g ℓ) + (τ ^ 2 * σ) • smallGateDir n d τ (ζ ℓ)) h)
        (rescIn x E Ed (τ, σ)) (Fin.last L) i
      = (n : ℝ) • rescIn x E Ed (τ, σ)
          + τ • ∑ k, rescTerm κ χ εg x E Ed w wd g ζ k (τ, σ) := by
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, sum_rescState_last_mhl, Nat.cast_smul_eq_nsmul]
  rw [← h2]
  rfl

end Rescaled

/-! ### Analytic dependence on `τ` and `σ` -/

omit [Fintype T] in
/-- The numbers of a gate are analytic in `τ`, `σ` where the streams are. -/
private theorem analytic_gateVal_mhl {c : Type} {εg : ℝ} (hεg : 0 < εg) (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) {u : ℝ × ℝ → Matrix T d ℝ}
    (hu : ∀ t j, AnalyticOnNhd ℝ (fun p => u p t j) Set.univ)
    {δ : ℝ × ℝ → Fin n → Matrix T d ℝ}
    (hδ : ∀ i t j, AnalyticOnNhd ℝ (fun p => δ p i t j) Set.univ) (t : T) (e : c) :
    AnalyticOnNhd ℝ (fun p => gateVal εg φ φd βd αd p (u p) (δ p) t e) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.1) Set.univ := analyticOnNhd_fst
  have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.2) Set.univ := analyticOnNhd_snd
  have hh : ∀ i t j, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (u p + p.1 • δ p i) t j) Set.univ :=
    fun i t j => (hu t j).add (h1.mul (hδ i t j))
  have hφ : ∀ q e, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (blockConst n φ
      + ((p.1 * p.2) • blockConst n (blockSum φd) + p.2 • blockDiff φd)) q e) Set.univ :=
    fun q e => analyticOnNhd_const.add (((h1.mul h2).mul analyticOnNhd_const).add
      (h2.mul analyticOnNhd_const))
  exact ((analyticOnNhd_const.add (((h1.pow 2).mul h2).mul analyticOnNhd_const)).mul
    (analytic_gate_mhl hεg hh hφ t e)).add ((h1.mul h2).mul analyticOnNhd_const)

omit [Fintype T] in
/-- The logits are analytic in `τ`, `σ` where the streams are. -/
private theorem analytic_logitVal_mhl {εg : ℝ} (hεg : 0 < εg) (φ : Matrix d (Fin n × Fin n) ℝ)
    (φd : Matrix (Fin n × d) (Fin n × Fin n) ℝ) (βd : Matrix (Fin n) (Fin n) ℝ) (αd : ℝ)
    {u : ℝ × ℝ → Matrix T d ℝ} (hu : ∀ t j, AnalyticOnNhd ℝ (fun p => u p t j) Set.univ)
    {δ : ℝ × ℝ → Fin n → Matrix T d ℝ}
    (hδ : ∀ i t j, AnalyticOnNhd ℝ (fun p => δ p i t j) Set.univ) (t : T) (r m : Fin n) :
    AnalyticOnNhd ℝ (fun p => logitVal εg φ φd βd αd p (u p) (δ p) t r m) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.1) Set.univ := analyticOnNhd_fst
  have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.2) Set.univ := analyticOnNhd_snd
  have hh : ∀ i t j, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (u p + p.1 • δ p i) t j) Set.univ :=
    fun i t j => (hu t j).add (h1.mul (hδ i t j))
  have hφ : ∀ q e, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (blockConst n φ
      + p.2 • blockConst n (blockSum φd)) q e) Set.univ :=
    fun q e => analyticOnNhd_const.add (h2.mul analyticOnNhd_const)
  have hs : AnalyticOnNhd ℝ (fun p => (stackRows (δ p) * blockDiff φd) t (r, m)) Set.univ := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun q _ => (hδ q.1 t q.2).mul analyticOnNhd_const
  exact ((analyticOnNhd_const.add (((h1.pow 2).mul h2).mul analyticOnNhd_const)).mul
    ((analytic_gate_mhl hεg hh hφ t (r, m)).add (h2.mul ((analytic_rmsFactor_mhl hεg
      (u := fun p => stackRows fun i => u p + p.1 • δ p i) fun q => hh q.1 t q.2).mul hs)))).add
    (h2.mul analyticOnNhd_const)

section Rescaled

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d) (ζ : Fin L → GateIn n d)

omit [Fintype T] [Fintype d] in
/-- The first state is analytic in `τ`, `σ`. -/
private theorem analytic_rescIn_mhl (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => rescIn x E Ed p t j) Set.univ := by
  simp only [rescIn, Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun q _ => analyticOnNhd_const.mul
    (analyticOnNhd_const.add (((analyticOnNhd_fst.pow 2).mul analyticOnNhd_snd).mul
      analyticOnNhd_const))

include hκ hχ hεg in
/-- The output of a layer is analytic in `τ`, `σ` where the streams are. -/
private theorem analytic_rescOut_mhl (k : Fin L) {δ : ℝ × ℝ → Fin n → Matrix T d ℝ}
    (hδ : ∀ i t j, AnalyticOnNhd ℝ (fun p => δ p i t j) Set.univ) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => rescOut κ χ εg x E Ed w wd g ζ p k (δ p) t j) Set.univ := by
  have hq : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => w k + (p.1 * p.2) • wd k) Set.univ :=
    analyticOnNhd_const.add ((analyticOnNhd_fst.mul analyticOnNhd_snd).smul analyticOnNhd_const)
  exact analytic_out_mhl (hκ k) (hχ k.castSucc) hq
    (c := fun p => rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p) (δ p))
    (h := fun p i => rescIn x E Ed p + p.1 • δ p i)
    (fun t i => (analytic_gateVal_mhl (hεg k) _ _ _ _ (analytic_rescIn_mhl x E Ed) hδ t i).sigmoid)
    (fun i t j => (analytic_rescIn_mhl x E Ed t j).add (analyticOnNhd_fst.mul (hδ i t j))) t j

include hκ hχ hεg in
/-- **The rescaled hidden states are analytic in `τ`, `σ`,** also at `τ = 0`. -/
private theorem analytic_rescState_mhl (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => rescState κ χ εg x E Ed w wd g ζ p ℓ i t j) Set.univ := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    simp only [rescState_succ_mhl]
    exact analytic_step_mhl
      (fun t r m => analytic_sinkhorn_mhl (fun r m => analytic_logitVal_mhl (hεg k) _ _ _ _
        (analytic_rescIn_mhl x E Ed) ih t r m) r m)
      (fun t i => analyticOnNhd_const.mul (analytic_gateVal_mhl (hεg k) _ _ _ _
        (analytic_rescIn_mhl x E Ed) ih t i).sigmoid) ih
      (analytic_rescOut_mhl hκ hχ hεg x E Ed w wd g ζ k ih) i t j

include hκ hχ hεg in
/-- The terms of the layers in the sum of the streams are analytic in `τ`, `σ`. -/
private theorem analytic_rescTerm_mhl (k : Fin L) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => rescTerm κ χ εg x E Ed w wd g ζ k p t j) Set.univ := by
  have h1 := analytic_rescState_mhl hκ hχ hεg x E Ed w wd g ζ k.castSucc
  have h2 : AnalyticOnNhd ℝ (fun p => ∑ i, (rescConn (εg k) (g k) (ζ k) p (rescIn x E Ed p)
      (rescState κ χ εg x E Ed w wd g ζ p k.castSucc)).b t i) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul
      (analytic_gateVal_mhl (hεg k) _ _ _ _ (analytic_rescIn_mhl x E Ed) h1 t i).sigmoid
  exact h2.mul (analytic_rescOut_mhl hκ hχ hεg x E Ed w wd g ζ k h1 t j)

end Rescaled

/-- **The mixed derivative.** If `f(0, σ)` does not depend on `σ`, then `∂_σ f(τ, 0) / τ` converges
to the derivative in `σ` of `g(σ) = ∂_τ f(0, σ)`, since the second derivative is symmetric. -/
private theorem tendsto_mixed_mhl {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {g : ℝ → ℝ}
    {c : ℝ} (h0 : ∀ σ, f (0, σ) = f (0, 0)) (hg : ∀ σ, HasDerivAt (fun τ => f (τ, σ)) (g σ) 0)
    (hc : HasDerivAt g c 0) :
    Tendsto (fun τ => τ⁻¹ * fderiv ℝ f (τ, 0) (0, 1)) (𝓝[≠] 0) (𝓝 c) := by
  have hd : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    (hf p (Set.mem_univ p)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (0, 0)) ((0 : ℝ), (0 : ℝ)) :=
    (hf.fderiv (0, 0) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  -- the lines `τ ↦ (τ, σ)` and `σ ↦ (τ, σ)`
  have hl1 : ∀ σ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ, σ)) ((1 : ℝ), (0 : ℝ)) τ := fun σ τ =>
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ σ)
  have hl2 : ∀ τ σ : ℝ, HasDerivAt (fun σ : ℝ => (τ, σ)) ((0 : ℝ), (1 : ℝ)) σ := fun τ σ =>
    (hasDerivAt_const σ τ).prodMk (hasDerivAt_id σ)
  -- `g(σ)` is the derivative of `f` along `(1, 0)`
  have hg' : ∀ σ, g σ = fderiv ℝ f (0, σ) (1, 0) := fun σ =>
    (hg σ).unique ((hd (0, σ)).comp_hasDerivAt (0 : ℝ) (hl1 σ 0))
  -- both second derivatives
  have happ : ∀ (v : ℝ × ℝ) {D : ℝ → ℝ × ℝ →L[ℝ] ℝ} {D' : ℝ × ℝ →L[ℝ] ℝ}, HasDerivAt D D' 0 →
      HasDerivAt (fun s => D s v) (D' v) 0 := fun v D D' h =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have h3 : HasDerivAt (fun σ => fderiv ℝ f (0, σ) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (1, 0)) 0 :=
    happ (1, 0) (HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => ((0 : ℝ), σ)) (0 : ℝ) h2 (hl2 0 0))
  have h4 : HasDerivAt (fun τ => fderiv ℝ f (τ, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1)) 0 :=
    happ (0, 1) (HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (τ, (0 : ℝ))) (0 : ℝ) h2 (hl1 0 0))
  have hsymm : fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) = c := by
    have h5 := second_derivative_symmetric (f := f) hd h2 (1, 0) (0, 1)
    rw [h5]
    refine h3.unique (hc.congr_of_eventuallyEq (Eventually.of_forall fun σ => (hg' σ).symm))
  -- the first derivative along `(0, 1)` vanishes at `τ = 0`
  have h6 : fderiv ℝ f (0, 0) (0, 1) = 0 := by
    have h7 := (hd (0, 0)).comp_hasDerivAt (0 : ℝ) (hl2 0 0)
    have h8 : HasDerivAt (fun σ : ℝ => f (0, σ)) 0 0 := by
      simp only [h0]
      exact hasDerivAt_const _ _
    exact h7.unique h8
  rw [hsymm, hasDerivAt_iff_tendsto_slope] at h4
  refine h4.congr' (Eventually.of_forall fun τ => ?_)
  rw [slope_def_field, h6, sub_zero, sub_zero, div_eq_inv_mul]

/-! ### The values and the derivatives at `τ = 0` -/

section Generic

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative in the first variable is the joint derivative along `(η, 0)`. -/
private theorem fderiv_fst_mhl {Φ : V → F → G} {a : V} {b : F}
    (h : DifferentiableAt ℝ (fun p : V × F => Φ p.1 p.2) (a, b)) (η : V) :
    fderiv ℝ (fun q => Φ q b) a η = fderiv ℝ (fun p : V × F => Φ p.1 p.2) (a, b) (η, 0) := by
  have h1 := h.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
  have h2 : HasFDerivAt (fun q => Φ q b) _ a := h1
  rw [h2.fderiv]
  rfl

/-- The derivative in the second variable is the joint derivative along `(0, η)`. -/
private theorem fderiv_snd_mhl {Φ : V → F → G} {a : V} {b : F}
    (h : DifferentiableAt ℝ (fun p : V × F => Φ p.1 p.2) (a, b)) (η : F) :
    fderiv ℝ (Φ a) b η = fderiv ℝ (fun p : V × F => Φ p.1 p.2) (a, b) (0, η) := by
  have h1 := h.hasFDerivAt.comp b (hasFDerivAt_prodMk_right (𝕜 := ℝ) a b)
  have h2 : HasFDerivAt (Φ a) _ b := h1
  rw [h2.fderiv]
  rfl

/-- The chain rule for a map of two variables along a curve. -/
private theorem hasDerivAt_two_mhl {Φ : V → F → G} {a : ℝ → V} {b : ℝ → F} {a₀ a' : V} {b₀ b' : F}
    (h : DifferentiableAt ℝ (fun p : V × F => Φ p.1 p.2) (a₀, b₀)) (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) (ha0 : a 0 = a₀) (hb0 : b 0 = b₀) :
    HasDerivAt (fun s => Φ (a s) (b s))
      (fderiv ℝ (fun q => Φ q b₀) a₀ a' + fderiv ℝ (Φ a₀) b₀ b') 0 := by
  subst ha0 hb0
  have h1 : HasDerivAt (fun s => Φ (a s) (b s))
      (fderiv ℝ (fun p : V × F => Φ p.1 p.2) (a 0, b 0) (a', b')) 0 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (ha.prodMk hb) rfl
  rw [fderiv_fst_mhl h, fderiv_snd_mhl h, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h1

/-- A continuous linear map along a curve. -/
private theorem hasDerivAt_clm_mhl (A : V →L[ℝ] F) {v : ℝ → V} {v' : V} {s : ℝ}
    (h : HasDerivAt v v' s) : HasDerivAt (fun s => A (v s)) (A v') s :=
  A.hasFDerivAt.comp_hasDerivAt s h

end Generic

/-- The product rule for an entry of a product of matrices. -/
private theorem hasDerivAt_mul_apply_mhl {l q c : Type*} [Fintype q] {A : ℝ → Matrix l q ℝ}
    {M : ℝ → Matrix q c ℝ} {A' : Matrix l q ℝ} {M' : Matrix q c ℝ} {s : ℝ} {t : l} {e : c}
    (hA : ∀ k, HasDerivAt (fun s => A s t k) (A' t k) s)
    (hM : ∀ k, HasDerivAt (fun s => M s k e) (M' k e) s) :
    HasDerivAt (fun s => (A s * M s) t e) ((A' * M s) t e + (A s * M') t e) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA k).fun_mul (hM k)
  simp only [Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- `a(τ) + τ f(τ)` has the derivative `f(0)` at `0`, if `a'(0) = 0`. -/
private theorem hasDerivAt_add_mul_mhl {a f : ℝ → ℝ} (ha : HasDerivAt a 0 0)
    (hf : DifferentiableAt ℝ f 0) : HasDerivAt (fun τ => a τ + τ * f τ) (f 0) 0 := by
  have h := ha.fun_add ((hasDerivAt_id (0 : ℝ)).fun_mul hf.hasDerivAt)
  simpa only [id_eq, zero_add, one_mul, zero_mul, add_zero] using h

section Gate

variable {c : Type} (φ : Matrix d c ℝ) (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ)

omit [Fintype T] in
/-- At `τ = 0` the numbers of a gate are `û φ̄`. -/
private theorem gateVal_zero_mhl (hn : 1 ≤ n) (εg σ : ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) :
    gateVal εg φ φd βd αd (0, σ) u δ t e = (Skips.rmsNorm εg u * φ) t e := by
  simp only [gateVal, zero_smul, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, one_mul, zero_add, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, gateState_mul_blockDiff_mhl, smul_zero, gateState_mul_blockConst_mhl hn]

/-- The derivative of the numbers of a gate in `τ`, at `τ = 0`, where the streams are
`u + τ v_i`. -/
private noncomputable def gateDot (εg : ℝ) (u : Matrix T d ℝ) (v : Fin n → Matrix T d ℝ) (σ : ℝ)
    (t : T) (e : c) : ℝ :=
  (stateDir εg u v * (blockConst n φ + σ • blockDiff φd)) t e
    + σ * ((Skips.rmsNorm εg u * blockSum φd) t e + βd e)

/-- **The derivative of a gate in `τ`** at `τ = 0`, for a fixed `σ`. -/
private theorem hasDerivAt_gateVal_mhl (hn : 1 ≤ n) {εg : ℝ} (hεg : 0 < εg) (σ : ℝ)
    {u : Matrix T d ℝ} {U : ℝ → Matrix T d ℝ} (hU : U 0 = u) {δ : ℝ → Fin n → Matrix T d ℝ}
    (hh : ∀ i t j, HasDerivAt (fun τ => (U τ + τ • δ τ i) t j) (δ 0 i t j) 0) (t : T) (e : c) :
    HasDerivAt (fun τ => gateVal εg φ φd βd αd (τ, σ) (U τ) (δ τ) t e)
      (gateDot φ φd βd εg u (δ 0) σ t e) 0 := by
  classical
  -- the state `ĥ` along the curve
  have h1 : HasDerivAt (fun τ => stackRows fun i => U τ + τ • δ τ i) (stackRows (δ 0)) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun q => hh q.1 t q.2
  have h2 : HasDerivAt (fun τ => gateState εg fun i => U τ + τ • δ τ i)
      (stateDir εg u (δ 0)) 0 :=
    (Skips.differentiable_rmsNorm hεg _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp only [hU, zero_smul, add_zero])
  have h3 : ∀ q, HasDerivAt (fun τ => gateState εg (fun i => U τ + τ • δ τ i) t q)
      (stateDir εg u (δ 0) t q) 0 := fun q => hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) q
  -- the matrix `φ` along the curve
  have hτ : HasDerivAt (fun τ : ℝ => τ * σ) σ 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const σ
  have h4 : ∀ q, HasDerivAt (fun τ : ℝ => (blockConst n φ
      + ((τ * σ) • blockConst n (blockSum φd) + σ • blockDiff φd)) q e)
      ((σ • blockConst n (blockSum φd)) q e) 0 := fun q =>
    ((hτ.mul_const _).add_const _).const_add _
  have h5 := hasDerivAt_mul_apply_mhl h3 h4
  -- the factor `1 + τ² σ α̇` does not move
  have h6 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2 * σ * αd) 0 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const σ).mul_const αd).const_add 1
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul]
  have h7 := (h6.fun_mul h5).fun_add (hτ.mul_const (βd e))
  refine h7.congr_deriv ?_
  simp only [hU, gateDot, zero_smul, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul, zero_add, Matrix.mul_smul, Matrix.smul_apply,
    gateState_mul_blockConst_mhl hn, smul_eq_mul]
  ring

/-- **The mixed derivative of a gate** is `gateDir`, if the changes `Γ_i` of the streams along `σ`
add up to zero. -/
private theorem hasDerivAt_gateDot_mhl (hn : 1 ≤ n) {εg : ℝ} (hεg : 0 < εg) (u : Matrix T d ℝ)
    {v : ℝ → Fin n → Matrix T d ℝ} {Γ : Fin n → Matrix T d ℝ}
    (hv : ∀ i t j, HasDerivAt (fun σ => v σ i t j) (Γ i t j) 0) (hΓ : ∀ t j, ∑ i, Γ i t j = 0)
    (t : T) (e : c) :
    HasDerivAt (fun σ => gateDot φ φd βd εg u (v σ) σ t e)
      (FirstOrder.gateDir εg u (v 0) φd βd t e) 0 := by
  have h1 : ∀ q, HasDerivAt (fun σ => stateDir εg u (v σ) t q) (stateDir εg u Γ t q) 0 := by
    intro q
    simp only [stateDir_apply_mhl hn hεg]
    exact ((hv q.1 t q.2).const_mul _).fun_sub (((HasDerivAt.fun_sum fun j _ =>
      (HasDerivAt.fun_sum fun i _ => hv i t j).const_mul (u t j)).div_const _).mul_const _
        |>.mul_const _)
  have hσ : ∀ a : ℝ, HasDerivAt (fun σ : ℝ => σ * a) a 0 := fun a => by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const a
  have h2 : ∀ q, HasDerivAt (fun σ : ℝ => (blockConst n φ + σ • blockDiff φd) q e)
      (blockDiff φd q e) 0 := fun q => (hσ _).const_add _
  have h3 := (hasDerivAt_mul_apply_mhl h1 h2).fun_add
    (hσ ((Skips.rmsNorm εg u * blockSum φd) t e + βd e))
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, stateDir_mul_blockConst_mhl hn hεg u hΓ,
    stateDir_mul_blockDiff_mhl hn hεg, zero_add, FirstOrder.gateDir, of_apply]
  ring

end Gate

omit [Fintype T] in
/-- "`𝟏^⊤ Γ_ℓ = 0`": the changes of the streams of order `τ⁻¹` add up to zero, since the columns of
`A_ℓ` add up to one and those of `Ȧ_ℓ` to zero. -/
theorem FirstOrder.sum_gamma {κ : Fin L → LayerSpec T d} (F : FirstOrder κ n) (εg : Fin L → ℝ)
    (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (ℓ : Fin (L + 1)) (t : T) (j : d) :
    ∑ i, F.gamma εg u ζ ℓ i t j = 0 := by
  induction ℓ using Fin.induction with
  | zero => exact Finset.sum_const_zero
  | succ k ih =>
    have h1 : ∀ m, ∑ i, F.mixDir εg u ζ k t i m = 0 := fun m => sum_col_fderiv_sinkhorn _ _ m
    have h2 : ∀ m, ∑ i, sinkhorn (F.Ω k t) i m = 1 := fun m =>
      sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem m
    simp only [gamma_succ, of_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i m => F.mixDir εg u ζ k t i m * _)]
    simp only [← Finset.sum_mul, h1, h2, one_mul, zero_mul, Finset.sum_const_zero, add_zero, ih]

section Rescaled

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
  (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d)
  (ζ : Fin L → GateIn n d)

omit [Fintype T] [Fintype d] in
/-- The first state at `τ = 0`. -/
private theorem rescIn_zero_mhl (σ : ℝ) : rescIn x E Ed (0, σ) = x * E := by
  simp only [rescIn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_smul,
    add_zero]

omit [Fintype T] in
include hn in
/-- The read gates at `τ = 0`. -/
private theorem rescConn_a_zero_mhl (σ : ℝ) (δ : Fin n → Matrix T d ℝ) (k : Fin L) (t : T)
    (i : Fin n) : (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ)) δ).a t i
      = (trueData κ χ εg w g (x * E)).a k t i := by
  rw [rescIn_zero_mhl]
  exact congrArg Real.sigmoid (gateVal_zero_mhl _ _ _ _ hn (εg k) σ (x * E) δ t i)

omit [Fintype T] in
include hn in
/-- The write gates at `τ = 0`. -/
private theorem rescConn_b_zero_mhl (σ : ℝ) (δ : Fin n → Matrix T d ℝ) (k : Fin L) (t : T)
    (i : Fin n) : (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ)) δ).b t i
      = (trueData κ χ εg w g (x * E)).b k t i := by
  rw [rescIn_zero_mhl]
  exact congrArg (fun z => 2 * Real.sigmoid z)
    (gateVal_zero_mhl _ _ _ _ hn (εg k) σ (x * E) δ t i)

omit [Fintype T] in
include hn in
/-- What a layer reads at `τ = 0`: `ā u`. -/
private theorem rescRead_zero_mhl (σ : ℝ) (δ : Fin n → Matrix T d ℝ) (k : Fin L) :
    (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ)) δ).read
        (fun i => rescIn x E Ed (0, σ) + (0 : ℝ) • δ i)
      = scaleRows (fun t => ∑ i, (trueData κ χ εg w g (x * E)).a k t i) (x * E) := by
  ext t j
  have h1 : (∑ i, (trueData κ χ εg w g (x * E)).a k t i) * (x * E) t j
      = scaleRows (fun t => ∑ i, (trueData κ χ εg w g (x * E)).a k t i) (x * E) t j := rfl
  rw [← h1, Finset.sum_mul, Connections.read, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rescConn_a_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, zero_smul, add_zero, rescIn_zero_mhl]

omit [Fintype T] in
include hn in
/-- The output of a layer at `τ = 0`. -/
private theorem rescOut_zero_mhl (σ : ℝ) (δ : Fin n → Matrix T d ℝ) (k : Fin L) :
    rescOut κ χ εg x E Ed w wd g ζ (0, σ) k δ = (trueData κ χ εg w g (x * E)).o k := by
  simp only [rescOut]
  rw [rescRead_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ σ δ k, zero_mul, zero_smul, add_zero]
  rfl

omit [Fintype T] in
include hn in
/-- The logits at `τ = 0`: `Ω_k`, plus `σ` times the change in equation (15). -/
private theorem logitVal_zero_mhl (σ : ℝ) (δ : Fin n → Matrix T d ℝ) (k : Fin L) (t : T)
    (r m : Fin n) :
    logitVal (εg k) (g k).2.2 (ζ k).2.2.1 (ζ k).2.2.2.1 (ζ k).2.2.2.2 (0, σ)
        (rescIn x E Ed (0, σ)) δ t r m
      = (trueData κ χ εg w g (x * E)).Ω k t r m
        + σ * FirstOrder.gateDir (εg k) (x * E) δ (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) t
          (r, m) := by
  have h1 : (trueData κ χ εg w g (x * E)).Ω k t r m
      = (Skips.rmsNorm (εg k) (x * E) * (g k).2.2) t (r, m) := rfl
  simp only [logitVal, of_apply, rescIn_zero_mhl, h1, FirstOrder.gateDir, zero_smul, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, one_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    gateState_mul_blockConst_mhl hn, rmsFactor_stackRows_mhl hn]
  ring

omit [Fintype T] in
include hn in
/-- The mixing matrix at `τ = 0` and `σ = 0`: `A_k`. -/
private theorem rescConn_A_zero_mhl (δ : Fin n → Matrix T d ℝ) (k : Fin L) (t : T) :
    (rescConn (εg k) (g k) (ζ k) (0, 0) (rescIn x E Ed (0, 0)) δ).A t
      = sinkhorn ((trueData κ χ εg w g (x * E)).Ω k t) := by
  refine congrArg sinkhorn (Matrix.ext fun r m => ?_)
  rw [logitVal_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, zero_mul, add_zero]

omit [Fintype T] in
include hn in
/-- **The derivative of the mixing matrix in `σ`,** at `τ = 0`: `Ȧ_k`, for streams with the value
`Δ` at `σ = 0`. -/
private theorem hasDerivAt_rescConn_A_mhl {δ : ℝ → Fin n → Matrix T d ℝ} (k : Fin L)
    (hδ0 : δ 0 = (trueData κ χ εg w g (x * E)).delta k.castSucc)
    (hδ : ∀ i t j, DifferentiableAt ℝ (fun σ => δ σ i t j) 0) (t : T) (i m : Fin n) :
    HasDerivAt (fun σ => (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ)) (δ σ)).A t i m)
      ((trueData κ χ εg w g (x * E)).mixDir εg (x * E) ζ k t i m) 0 := by
  have h1 : HasDerivAt (fun σ => logitVal (εg k) (g k).2.2 (ζ k).2.2.1 (ζ k).2.2.2.1 (ζ k).2.2.2.2
      (0, σ) (rescIn x E Ed (0, σ)) (δ σ) t)
      (Matrix.of fun r m => FirstOrder.gateDir (εg k) (x * E) (δ 0) (ζ k).2.2.1
        (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m)) 0 := by
    refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun m => ?_
    simp only [logitVal_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, of_apply]
    have h2 : DifferentiableAt ℝ (fun σ => FirstOrder.gateDir (εg k) (x * E) (δ σ) (ζ k).2.2.1
        (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m)) 0 := by
      have h3 : DifferentiableAt ℝ
          (fun σ => (stackRows (δ σ) * blockDiff (ζ k).2.2.1) t (r, m)) 0 := by
        simp only [Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun q _ => (hδ q.1 t q.2).mul_const _
      exact (h3.const_mul _).const_add _
    exact hasDerivAt_add_mul_mhl (hasDerivAt_const (0 : ℝ) _) h2
  have h4 := (analyticOnNhd_sinkhorn _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) h1 (y := (trueData κ χ εg w g (x * E)).Ω k t)
      (Matrix.ext fun r m => by
        rw [logitVal_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, zero_mul, add_zero])
  rw [hδ0] at h4
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 i) m

omit [Fintype T] in
include hn in
/-- The recursion of the rescaled states at `τ = 0`. -/
private theorem rescState_zero_succ_mhl (σ : ℝ) (k : Fin L) (i : Fin n) (t : T) (j : d) :
    rescState κ χ εg x E Ed w wd g ζ (0, σ) k.succ i t j
      = ∑ m, (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ))
          (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc)).A t i m
            * rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc m t j
        + (trueData κ χ εg w g (x * E)).b k t i * (trueData κ χ εg w g (x * E)).o k t j := by
  rw [rescState_succ_mhl, rescOut_zero_mhl hn, Connections.step, of_apply,
    rescConn_b_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ]

omit [Fintype T] in
include hn in
/-- **The rescaled states at `τ = 0`** are `Δ_ℓ`, and their derivative in `σ` is `Γ_ℓ`. -/
private theorem rescState_zero_mhl (ℓ : Fin (L + 1)) :
    rescState κ χ εg x E Ed w wd g ζ (0, 0) ℓ = (trueData κ χ εg w g (x * E)).delta ℓ
      ∧ ∀ i t j, HasDerivAt (fun σ => rescState κ χ εg x E Ed w wd g ζ (0, σ) ℓ i t j)
        ((trueData κ χ εg w g (x * E)).gamma εg (x * E) ζ ℓ i t j) 0 := by
  induction ℓ using Fin.induction with
  | zero =>
    have h0 : ∀ p, rescState κ χ εg x E Ed w wd g ζ p 0 = 0 := fun _ => rfl
    refine ⟨h0 _, fun i t j => ?_⟩
    simp only [h0, FirstOrder.gamma_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    constructor
    · funext i
      ext t j
      rw [rescState_zero_succ_mhl hn, FirstOrder.delta_succ, ih0]
      simp only [rescConn_A_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ]
      rfl
    · intro i t j
      simp only [rescState_zero_succ_mhl hn]
      have hA : ∀ m, HasDerivAt (fun σ => (rescConn (εg k) (g k) (ζ k) (0, σ) (rescIn x E Ed (0, σ))
          (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc)).A t i m)
          ((trueData κ χ εg w g (x * E)).mixDir εg (x * E) ζ k t i m) 0 := fun m =>
        hasDerivAt_rescConn_A_mhl
          (δ := fun σ => rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) hn x E Ed w g ζ k ih0
          (fun i t j => (ih1 i t j).differentiableAt) t i m
      have h5 := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => (hA m).fun_mul (ih1 m t j)
      refine (h5.add_const _).congr_deriv ?_
      simp only [FirstOrder.gamma_succ, of_apply]
      rw [ih0, rescConn_A_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => add_comm _ _

end Rescaled

section Rescaled

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
  (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d)
  (ζ : Fin L → GateIn n d)

/-- The derivative in `τ`, at `τ = 0`, of what the layer `k` reads, when the streams are
`u + τ v_i`. Here `εg` is the constant of the gates of this layer. -/
private noncomputable def readDot (F : FirstOrder κ n) (εg : ℝ) (φ : Matrix d (Fin n) ℝ)
    (ζ : GateIn n d) (u : Matrix T d ℝ) (k : Fin L) (v : Fin n → Matrix T d ℝ) (σ : ℝ) :
    Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, F.a k t i * (1 - F.a k t i)
      * gateDot φ ζ.1.1 ζ.1.2.1 εg u v σ t i) * u t j + ∑ i, F.a k t i * v i t j

/-- The derivative in `τ`, at `τ = 0`, of the term of the layer `k`, when the streams are
`u + τ v_i`. Here `χ` is the normalization of this layer and `εg` the constant of its gates. -/
private noncomputable def termDot (F : FirstOrder κ n) (χ : Normalization) (εg : ℝ)
    (g : GateBar n d) (ζ : GateIn n d) (u : Matrix T d ℝ) (k : Fin L) (q : (κ k).Wt)
    (v : Fin n → Matrix T d ℝ) (σ : ℝ) : Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, F.b k t i * (1 - F.b k t i / 2)
      * gateDot g.2.1 ζ.2.1.1 ζ.2.1.2.1 εg u v σ t i) * F.o k t j
    + (∑ i, F.b k t i) * (F.P k (σ • q)
      + F.V k (fderiv ℝ χ.map (scaleRows (fun t => ∑ i, F.a k t i) u)
        (readDot F εg g.1 ζ u k v σ))) t j

include hκ hχ hεg in
/-- The streams along `τ`, for a fixed `σ`. -/
private theorem hasDerivAt_streams_mhl (σ : ℝ) (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    HasDerivAt (fun τ => (rescIn x E Ed (τ, σ)
        + τ • rescState κ χ εg x E Ed w wd g ζ (τ, σ) ℓ i) t j)
      (rescState κ χ εg x E Ed w wd g ζ (0, σ) ℓ i t j) 0 := by
  -- the first state moves with `τ²`
  have h1 : HasDerivAt (fun τ => rescIn x E Ed (τ, σ) t j) 0 0 := by
    have h2 : ∀ τ : ℝ, rescIn x E Ed (τ, σ) t j
        = (x * E) t j + τ * (τ * (σ * (x * Ed) t j)) := by
      intro τ
      simp only [rescIn, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    simp only [h2]
    have h3 := hasDerivAt_add_mul_mhl (hasDerivAt_const (0 : ℝ) ((x * E) t j))
      (f := fun τ => τ * (σ * (x * Ed) t j)) (differentiableAt_id.mul_const _)
    rwa [zero_mul] at h3
  have h4 : DifferentiableAt ℝ (fun τ => rescState κ χ εg x E Ed w wd g ζ (τ, σ) ℓ i t j) 0 := by
    have h5 : DifferentiableAt ℝ (fun τ : ℝ => (τ, σ)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const σ)
    exact ((analytic_rescState_mhl hκ hχ hεg x E Ed w wd g ζ ℓ i t j) (0, σ)
      (Set.mem_univ _)).differentiableAt.comp (0 : ℝ) h5
  exact hasDerivAt_add_mul_mhl h1 h4

include hκ hχ hεg hn in
/-- **The derivative of the term of a layer in `τ`,** at `τ = 0`, for a fixed `σ`. -/
private theorem hasDerivAt_rescTerm_mhl (σ : ℝ) (k : Fin L) (t : T) (j : d) :
    HasDerivAt (fun τ => rescTerm κ χ εg x E Ed w wd g ζ k (τ, σ) t j)
      (termDot (trueData κ χ εg w g (x * E)) (χ k.castSucc) (εg k) (g k) (ζ k) (x * E) k (wd k)
        (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ t j) 0 := by
  have hh := hasDerivAt_streams_mhl hκ hχ hεg x E Ed w wd g ζ σ k.castSucc
  have hin := rescIn_zero_mhl x E Ed σ
  -- the gates
  have ha : ∀ t i, HasDerivAt (fun τ => (rescConn (εg k) (g k) (ζ k) (τ, σ) (rescIn x E Ed (τ, σ))
      (rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc)).a t i)
      ((trueData κ χ εg w g (x * E)).a k t i * (1 - (trueData κ χ εg w g (x * E)).a k t i)
        * gateDot (g k).1 (ζ k).1.1 (ζ k).1.2.1 (εg k) (x * E)
          (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ t i) 0 := by
    intro t i
    have h1 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hasDerivAt_gateVal_mhl (g k).1
      (ζ k).1.1 (ζ k).1.2.1 (ζ k).1.2.2 hn (hεg k) σ hin (U := fun τ => rescIn x E Ed (τ, σ))
      (δ := fun τ => rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc) hh t i)
    rw [hin, gateVal_zero_mhl _ _ _ _ hn] at h1
    exact h1
  have hb : ∀ t i, HasDerivAt (fun τ => (rescConn (εg k) (g k) (ζ k) (τ, σ) (rescIn x E Ed (τ, σ))
      (rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc)).b t i)
      ((trueData κ χ εg w g (x * E)).b k t i * (1 - (trueData κ χ εg w g (x * E)).b k t i / 2)
        * gateDot (g k).2.1 (ζ k).2.1.1 (ζ k).2.1.2.1 (εg k) (x * E)
          (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ t i) 0 := by
    intro t i
    have h1 := ((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hasDerivAt_gateVal_mhl (g k).2.1
      (ζ k).2.1.1 (ζ k).2.1.2.1 (ζ k).2.1.2.2 hn (hεg k) σ hin (U := fun τ => rescIn x E Ed (τ, σ))
      (δ := fun τ => rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc) hh t i)).const_mul 2
    rw [hin, gateVal_zero_mhl _ _ _ _ hn] at h1
    refine h1.congr_deriv ?_
    have h2 : (trueData κ χ εg w g (x * E)).b k t i
        = 2 * Real.sigmoid ((Skips.rmsNorm (εg k) (x * E) * (g k).2.1) t i) := rfl
    rw [h2]
    ring
  -- what the layer reads
  have hr : HasDerivAt (fun τ => (rescConn (εg k) (g k) (ζ k) (τ, σ) (rescIn x E Ed (τ, σ))
      (rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc)).read fun i => rescIn x E Ed (τ, σ)
        + τ • rescState κ χ εg x E Ed w wd g ζ (τ, σ) k.castSucc i)
      (readDot (trueData κ χ εg w g (x * E)) (εg k) (g k).1 (ζ k) (x * E) k
        (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ) 0 := by
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => ?_
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (ha t i).fun_mul (hh i t j)
    refine h1.congr_deriv ?_
    simp only [readDot, of_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rescConn_a_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ, zero_smul, add_zero, hin]
  -- the normalization of the layer and the layer
  have hr0 := rescRead_zero_mhl (κ := κ) (χ := χ) (εg := εg) hn x E Ed w g ζ σ
    (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) k
  have hv := ((analytic_map_mhl (hχ k.castSucc)) _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hr hr0.symm
  have hq : HasDerivAt (fun τ : ℝ => w k + (τ * σ) • wd k) (σ • wd k) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const σ).smul_const (wd k)).const_add (w k)
    rwa [one_mul] at h1
  have ho := hasDerivAt_two_mhl (Φ := (κ k).out) (a₀ := w k)
    (b₀ := layerInput (χ k.castSucc) (readGate (εg k) (g k) (x * E)) (x * E))
    ((hκ k) _ (Set.mem_univ _)).differentiableAt hq hv
    (by simp only [zero_mul, zero_smul, add_zero]) (congrArg (χ k.castSucc).map hr0)
  have ho' := hasDerivAt_pi.1 (hasDerivAt_pi.1 ho t) j
  -- the product
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hb t i).fun_mul ho'
  exact h1.congr_deriv (congrArg₂ (· + ·)
    (congrArg₂ (· * ·) rfl (congrFun (congrFun (rescOut_zero_mhl hn x E Ed w wd g ζ σ
      (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) k) t) j))
    (congrArg₂ (· * ·) (Finset.sum_congr rfl fun i _ => rescConn_b_zero_mhl (κ := κ) (χ := χ)
      hn x E Ed w g ζ σ _ k t i) rfl))

include hεg hn in
/-- **The mixed derivative of the term of a layer** is `Ψ_k` of equation (17). -/
private theorem hasDerivAt_termDot_mhl (k : Fin L) (t : T) (j : d) :
    HasDerivAt (fun σ => termDot (trueData κ χ εg w g (x * E)) (χ k.castSucc) (εg k) (g k)
        (ζ k) (x * E) k (wd k) (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ t j)
      ((trueData κ χ εg w g (x * E)).psiLayer χ εg (x * E) k (wd, ζ) t j) 0 := by
  obtain ⟨h0, h1⟩ := rescState_zero_mhl (κ := κ) (χ := χ) (εg := εg) hn x E Ed w wd g ζ k.castSucc
  have hΓ := (trueData κ χ εg w g (x * E)).sum_gamma εg (x * E) ζ k.castSucc
  -- the gates
  have ha := fun t i => (hasDerivAt_gateDot_mhl (g k).1 (ζ k).1.1 (ζ k).1.2.1 hn (hεg k)
    (x * E) h1 hΓ t i).const_mul ((trueData κ χ εg w g (x * E)).a k t i
      * (1 - (trueData κ χ εg w g (x * E)).a k t i))
  have hb := fun i => (hasDerivAt_gateDot_mhl (g k).2.1 (ζ k).2.1.1 (ζ k).2.1.2.1 hn (hεg k)
    (x * E) h1 hΓ t i).const_mul ((trueData κ χ εg w g (x * E)).b k t i
      * (1 - (trueData κ χ εg w g (x * E)).b k t i / 2))
  rw [h0] at ha hb
  -- what the layer reads
  have hr : HasDerivAt (fun σ => readDot (trueData κ χ εg w g (x * E)) (εg k) (g k).1 (ζ k)
      (x * E) k (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ)
      ((trueData κ χ εg w g (x * E)).inputDir εg (x * E) ζ k) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j =>
      ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ha t i).mul_const _).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i t j).const_mul _)
  have hv := hasDerivAt_clm_mhl (fderiv ℝ ((κ k).out (w k))
    (layerInput (χ k.castSucc) (readGate (εg k) (g k) (x * E)) (x * E))) (hasDerivAt_clm_mhl
      (fderiv ℝ (χ k.castSucc).map
        (scaleRows (fun t => ∑ i, (trueData κ χ εg w g (x * E)).a k t i) (x * E))) hr)
  have hq : HasDerivAt (fun σ : ℝ => (trueData κ χ εg w g (x * E)).P k (σ • wd k))
      ((trueData κ χ εg w g (x * E)).P k (wd k)) 0 := by
    have h2 := (hasDerivAt_id (0 : ℝ)).smul_const ((trueData κ χ εg w g (x * E)).P k (wd k))
    rw [one_smul] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun σ => map_smul _ _ _)
  have hs := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hq.fun_add hv) t) j
  have h3 := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hb i).mul_const
    ((trueData κ χ εg w g (x * E)).o k t j)).fun_add
      (hs.const_mul (∑ i, (trueData κ χ εg w g (x * E)).b k t i))
  refine h3.congr_deriv ?_
  rw [add_comm]
  rfl

include hκ hχ hεg hn in
/-- **`τ⁻¹ ∂_σ` of the terms of the layers converges to `Ψ`,** entry by entry. -/
private theorem tendsto_rescTerm_mhl (t : T) (j : d) :
    Tendsto (fun τ => τ⁻¹ * fderiv ℝ
        (fun p => (∑ k, rescTerm κ χ εg x E Ed w wd g ζ k p) t j) (τ, 0) (0, 1)) (𝓝[≠] 0)
      (𝓝 ((trueData κ χ εg w g (x * E)).psi χ εg (x * E) (wd, ζ) t j)) := by
  simp only [FirstOrder.psi_apply, Matrix.sum_apply]
  refine tendsto_mixed_mhl (g := fun σ => ∑ k, termDot (trueData κ χ εg w g (x * E))
    (χ k.castSucc) (εg k) (g k) (ζ k) (x * E) k (wd k)
    (rescState κ χ εg x E Ed w wd g ζ (0, σ) k.castSucc) σ t j)
    (Finset.analyticOnNhd_fun_sum _ fun k _ =>
      analytic_rescTerm_mhl hκ hχ hεg x E Ed w wd g ζ k t j) (fun σ => ?_)
    (fun σ => HasDerivAt.fun_sum fun k _ =>
      hasDerivAt_rescTerm_mhl hκ hχ hεg hn x E Ed w wd g ζ σ k t j)
    (HasDerivAt.fun_sum fun k _ => hasDerivAt_termDot_mhl hεg hn x E Ed w wd g ζ k t j)
  -- at `τ = 0` nothing depends on `σ`
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rescTerm, of_apply, rescConn_b_zero_mhl (κ := κ) (χ := χ) hn x E Ed w g ζ,
    rescOut_zero_mhl hn]

end Rescaled

/-! ### The limit -/

omit [Fintype dOut] in
/-- The derivative of a normalization is continuous in the point and the direction together, and
so is the derivative of the readout. -/
private theorem continuous_readout_mhl {χ : Normalization} (hχ : χ.Pos) (D Dd : Matrix d dOut ℝ) :
    Continuous fun p : Matrix T d ℝ × Matrix T d ℝ =>
      fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.1 p.2 * D + χ.map p.1 * Dd := by
  have h1 : ContDiff ℝ 1 (χ.map : Matrix T d ℝ → Matrix T d ℝ) :=
    contDiff_iff_contDiffAt.2 fun h => (analytic_map_mhl hχ h (Set.mem_univ _)).contDiffAt
  have h2 : Continuous fun p : Matrix T d ℝ × Matrix T d ℝ =>
      fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.1 p.2 :=
    h1.continuous_fderiv_apply one_ne_zero
  have h3 : Continuous fun p : Matrix T d ℝ × Matrix T d ℝ => χ.map p.1 :=
    h1.continuous.comp continuous_fst
  exact (h2.matrix_mul continuous_const).add (h3.matrix_mul continuous_const)

section Rescaled

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d) (ζ : Fin L → GateIn n d)
  (D Dd : Matrix d dOut ℝ)

/-- The sum of the terms of all layers. -/
private noncomputable def rescSum (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d)
    (ζ : Fin L → GateIn n d) (p : ℝ × ℝ) : Matrix T d ℝ :=
  ∑ k, rescTerm κ χ εg x E Ed w wd g ζ k p

/-- The derivative in `σ`, at `σ = 0`, of the sum of the terms of all layers. -/
private noncomputable def rescSumDir (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w wd : LayerWts κ) (g : Fin L → GateBar n d)
    (ζ : Fin L → GateIn n d) (τ : ℝ) : Matrix T d ℝ :=
  Matrix.of fun t j => fderiv ℝ (fun p => rescSum κ χ εg x E Ed w wd g ζ p t j) (τ, 0) (0, 1)

include hκ hχ hεg in
/-- The sum of the terms of all layers is analytic in `τ`, `σ`. -/
private theorem analytic_rescSum_mhl (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => rescSum κ χ εg x E Ed w wd g ζ p t j) Set.univ := by
  simp only [rescSum, Matrix.sum_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ =>
    analytic_rescTerm_mhl hκ hχ hεg x E Ed w wd g ζ k t j

include hκ hχ hεg in
/-- **The derivative of the output for `τ ≠ 0`,** along the rescaled direction. -/
private theorem fderiv_mhcFam_mhl {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (fun θ => mhcFam κ χ εg n θ x) (smallMhc κ E w g D τ)
        (smallMhcDir κ n τ (Ed, (wd, ζ), Dd))
      = fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ)
          ((n : ℝ) • (x * E) + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, 0))
          ((n : ℝ) • (x * Ed) + τ⁻¹ • rescSumDir κ χ εg x E Ed w wd g ζ τ) * D
        + (χ (Fin.last L)).map ((n : ℝ) • (x * E)
            + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, 0)) * Dd := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  -- the line `σ ↦ θ + τ² σ θ̇` and the derivative of the output along it
  have hs : ∀ a : ℝ, HasDerivAt (fun σ : ℝ => a * σ) a 0 := fun a => by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul a
  have h1 : HasDerivAt (fun σ : ℝ => smallMhc κ E w g D τ
      + (τ ^ 2 * σ) • smallMhcDir κ n τ (Ed, (wd, ζ), Dd))
      (τ ^ 2 • smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) 0 := ((hs _).smul_const _).const_add _
  have h2 := (analyticOnNhd_mhcFam κ hκ hχ hεg n x (smallMhc κ E w g D τ)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by rw [mul_zero, zero_smul, add_zero])
  -- the same output in the variables `τ` and `σ`
  have hin : ∀ σ, rescIn x E Ed (τ, σ) = x * E + (τ ^ 2 * σ) • (x * Ed) := fun σ => by
    rw [rescIn, Matrix.mul_add, Matrix.mul_smul]
  have h3 : ∀ σ, mhcFam κ χ εg n (smallMhc κ E w g D τ
        + (τ ^ 2 * σ) • smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) x
      = (χ (Fin.last L)).map ((n : ℝ) • (x * E + (τ ^ 2 * σ) • (x * Ed))
          + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, σ)) * (D + (τ ^ 2 * σ) • Dd) := fun σ => by
    rw [mhcFam_eq_mhl κ χ εg x E Ed w wd g ζ D Dd hτ σ, hin]
    rfl
  -- the derivative of the sum of the streams
  have h4 : HasDerivAt (fun σ => (n : ℝ) • (x * E + (τ ^ 2 * σ) • (x * Ed))
      + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, σ))
      (τ ^ 2 • ((n : ℝ) • (x * Ed) + τ⁻¹ • rescSumDir κ χ εg x E Ed w wd g ζ τ)) 0 := by
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => ?_
    have h5 : HasDerivAt (fun σ => rescSum κ χ εg x E Ed w wd g ζ (τ, σ) t j)
        (rescSumDir κ χ εg x E Ed w wd g ζ τ t j) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (τ, σ)) (0 : ℝ)
        (analytic_rescSum_mhl hκ hχ hεg x E Ed w wd g ζ t j (τ, 0)
          (Set.mem_univ _)).differentiableAt.hasFDerivAt
        ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id (0 : ℝ)))
    have h6 := ((((hs (τ ^ 2)).mul_const ((x * Ed) t j)).const_add ((x * E) t j)).const_mul
      (n : ℝ)).fun_add (h5.const_mul τ)
    refine h6.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
  have h7 := (analytic_map_mhl (hχ (Fin.last L)) _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) h4
      (y := (n : ℝ) • (x * E) + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, 0))
      (by simp only [mul_zero, zero_smul, add_zero])
  -- compare the two derivatives, entry by entry
  ext t o
  have h8 := hasDerivAt_mul_apply_mhl (fun k => hasDerivAt_pi.1 (hasDerivAt_pi.1 h7 t) k)
    (M := fun σ => D + (τ ^ 2 * σ) • Dd) (M' := τ ^ 2 • Dd) (e := o)
    (fun k => ((hs (τ ^ 2)).mul_const (Dd k o)).const_add (D k o))
  have h9 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) o
  have h10 : HasDerivAt (fun σ => mhcFam κ χ εg n (smallMhc κ E w g D τ
        + (τ ^ 2 * σ) • smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) x t o) _ 0 := h9
  simp only [h3] at h10
  have h11 := h10.unique h8
  have h12 : fderiv ℝ (fun θ => mhcFam κ χ εg n θ x) (smallMhc κ E w g D τ)
      (τ ^ 2 • smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) t o
      = τ ^ 2 * fderiv ℝ (fun θ => mhcFam κ χ εg n θ x) (smallMhc κ E w g D τ)
        (smallMhcDir κ n τ (Ed, (wd, ζ), Dd)) t o := by
    rw [map_smul]
    rfl
  refine mul_left_cancel₀ hτ2 (h12.symm.trans (h11.trans ?_))
  rw [map_smul]
  simp only [Function.comp_apply, mul_zero, zero_smul, add_zero, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
  rfl

end Rescaled

/-- **The step "Small writes" of the proof of Theorem 5:** as `τ → 0`, the derivative of the output
of the mHC network at `smallMhc` along the rescaled direction converges to the expression of Lemma 7
with `m = n` and `Ψ = ∑_k Ψ_k` of equation (17). The normalization in this expression is that of the
readout, `χ (Fin.last L)`; those of the layers enter `Ψ_k`. -/
theorem tendsto_fderiv_mhcFam (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ)
    (η : Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d)) × Matrix d dOut ℝ) :
    Tendsto (fun τ => fderiv ℝ (fun θ => mhcFam κ χ εg n θ x) (smallMhc κ E w g D τ)
        (smallMhcDir κ n τ η)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
          ((n : ℝ) • (x * η.1)
            + (trueData κ χ εg w g (x * E)).psi χ εg (x * E) η.2.1) * D
        + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * η.2.2)) := by
  obtain ⟨Ed, ⟨wd, ζ⟩, Dd⟩ := η
  -- the sum of the streams converges to `n u`
  have h1 : Tendsto (fun τ => (n : ℝ) • (x * E) + τ • rescSum κ χ εg x E Ed w wd g ζ (τ, 0))
      (𝓝[≠] 0) (𝓝 ((n : ℝ) • (x * E))) := by
    refine tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
    have h2 : Continuous fun p => rescSum κ χ εg x E Ed w wd g ζ p t j :=
      continuousOn_univ.1 (analytic_rescSum_mhl hκ hχ hεg x E Ed w wd g ζ t j).continuousOn
    have h3 : Continuous fun τ : ℝ => ((n : ℝ) • (x * E)) t j
        + τ * rescSum κ χ εg x E Ed w wd g ζ (τ, 0) t j :=
      continuous_const.add (continuous_id.mul
        (h2.comp (continuous_id.prodMk continuous_const)))
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul, add_zero] at h4
    exact h4
  -- and its derivative to `n x Ė + Ψ`
  have h5 : Tendsto (fun τ => (n : ℝ) • (x * Ed)
        + τ⁻¹ • rescSumDir κ χ εg x E Ed w wd g ζ τ) (𝓝[≠] 0)
      (𝓝 ((n : ℝ) • (x * Ed)
        + (trueData κ χ εg w g (x * E)).psi χ εg (x * E) (wd, ζ))) :=
    tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j =>
      (tendsto_rescTerm_mhl hκ hχ hεg hn x E Ed w wd g ζ t j).const_add _
  have h6 := ((continuous_readout_mhl (hχ (Fin.last L)) D Dd).tendsto _).comp (h1.prodMk_nhds h5)
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (fderiv_mhcFam_mhl hκ hχ hεg x E Ed w wd g ζ D Dd hτ).symm

/-! ### The bound -/

section Bounded

variable {ι : Type*}

/-- A family of numbers is bounded. -/
private def BddFam (f : ι → ℝ) : Prop := ∃ C, ∀ u, |f u| ≤ C

/-- A constant family is bounded. -/
private theorem BddFam.const (c : ℝ) : BddFam fun _ : ι => c := ⟨|c|, fun _ => le_rfl⟩

/-- Sums of bounded families are bounded. -/
private theorem BddFam.add {f f' : ι → ℝ} (hf : BddFam f) (hf' : BddFam f') :
    BddFam fun u => f u + f' u := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  exact ⟨C + C', fun u => (abs_add_le _ _).trans (add_le_add (hC u) (hC' u))⟩

/-- Products of bounded families are bounded. -/
private theorem BddFam.mul {f f' : ι → ℝ} (hf : BddFam f) (hf' : BddFam f') :
    BddFam fun u => f u * f' u := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  refine ⟨C * C', fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC u) (hC' u) (abs_nonneg _) ((abs_nonneg _).trans (hC u))

/-- Differences of bounded families are bounded. -/
private theorem BddFam.sub {f f' : ι → ℝ} (hf : BddFam f) (hf' : BddFam f') :
    BddFam fun u => f u - f' u := by
  have h := hf.add ((BddFam.const (-1)).mul hf')
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h

/-- Finite sums of bounded families are bounded. -/
private theorem BddFam.sum {κ : Type*} (s : Finset κ) {f : κ → ι → ℝ} (h : ∀ k, BddFam (f k)) :
    BddFam fun u => ∑ k ∈ s, f k u := by
  choose C hC using h
  exact ⟨∑ k ∈ s, C k, fun u => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => hC k u)⟩

/-- Matrices with bounded entries are bounded. -/
private theorem exists_norm_le_mhl {l m : Type*} [Fintype l] [Fintype m] {f : ι → Matrix l m ℝ}
    (h : ∀ i j, BddFam fun u => f u i j) : ∃ C, ∀ u, ‖f u‖ ≤ C := by
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, fun u => ?_⟩
  have h0 : 0 ≤ ∑ i, ∑ j, |C i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine (Matrix.norm_le_iff h0).2 fun i j => ?_
  refine ((hC i j u).trans (le_abs_self _)).trans ?_
  exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- A continuous function of bounded points of a proper space is bounded. -/
private theorem BddFam.comp_continuous {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {G : V → ℝ} (hG : Continuous G) {f : ι → V} (hf : ∃ C, ∀ u, ‖f u‖ ≤ C) :
    BddFam fun u => G (f u) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) B).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨C, fun u => hC _ (mem_closedBall_zero_iff.2 (hB u))⟩

omit [Fintype T] in
/-- The factor `ς(u)^{-1/2}` is bounded. -/
private theorem bdd_rmsFactor_mhl {ε : ℝ} (hε : 0 < ε) (f : ι → Matrix T d ℝ) (t : T) :
    BddFam fun u => rmsFactor ε (f u) t := by
  refine ⟨(Real.sqrt ε)⁻¹, fun u => ?_⟩
  have h1 : ε ≤ (f u t ⬝ᵥ f u t) / (Fintype.card d : ℝ) + ε :=
    le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (f u t j))
      (Nat.cast_nonneg _))
  have h2 : 0 ≤ rmsFactor ε (f u) t := inv_nonneg.2 (Real.sqrt_nonneg _)
  exact (abs_of_nonneg h2).trans_le (inv_anti₀ (Real.sqrt_pos.2 hε) (Real.sqrt_le_sqrt h1))

omit [Fintype T] in
/-- The entries of `N(u)` are bounded. -/
private theorem bdd_rmsNorm_mhl {ε : ℝ} (hε : 0 < ε) (f : ι → Matrix T d ℝ) (t : T) (j : d) :
    BddFam fun u => Skips.rmsNorm ε (f u) t j := by
  refine ⟨Real.sqrt (Fintype.card d), fun u => Real.abs_le_sqrt ?_⟩
  have hc : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have hq := sigma_pos_mhl hε (f u) t
  have h1 : Skips.rmsNorm ε (f u) t j = rmsFactor ε (f u) t * f u t j := rfl
  have h2 : f u t j ^ 2 ≤ f u t ⬝ᵥ f u t := by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j => f u t j * f u t j)
      (fun j _ => mul_self_nonneg (f u t j)) (Finset.mem_univ j)
  have h3 : (f u t ⬝ᵥ f u t / (Fintype.card d : ℝ) + ε) * Fintype.card d
      = f u t ⬝ᵥ f u t + ε * Fintype.card d := by
    field_simp
  have h4 : Skips.rmsNorm ε (f u) t j ^ 2 ≤ Fintype.card d := by
    rw [h1, rmsFactor, mul_pow, inv_pow, Real.sq_sqrt hq.le, inv_mul_le_iff₀ hq, h3]
    nlinarith
  exact h4

/-- **The derivative of RMSNorm at `ā u` along `α u + z` is bounded** if `α / ā` and `z` are: along
`h` itself it is `(1 - ‖v‖² / d) v` for `v = N(h)`. -/
private theorem bdd_fderiv_rmsNorm_mhl [DecidableEq d] {ε : ℝ} (hε : 0 < ε)
    {f z : ι → Matrix T d ℝ} {c : ι → T → ℝ} (hc : ∀ t, BddFam fun u => c u t)
    (hz : ∀ t j, BddFam fun u => z u t j) (t : T) (j : d) :
    BddFam fun u => fderiv ℝ (Skips.rmsNorm ε) (f u)
      (Matrix.of fun t j => c u t * f u t j + z u t j) t j := by
  have h1 : ∀ u, fderiv ℝ (Skips.rmsNorm ε) (f u)
      (Matrix.of fun t j => c u t * f u t j + z u t j) t j
      = c u t * Skips.rmsNorm ε (f u) t j + rmsFactor ε (f u) t * z u t j
        - (∑ l, Skips.rmsNorm ε (f u) t l
            * (c u t * Skips.rmsNorm ε (f u) t l + rmsFactor ε (f u) t * z u t l))
          * (Fintype.card d : ℝ)⁻¹ * Skips.rmsNorm ε (f u) t j := by
    intro u
    have h2 : ∀ l, Skips.rmsNorm ε (f u) t l = rmsFactor ε (f u) t * f u t l := fun _ => rfl
    have h3 := congrFun (congrFun (Skips.fderiv_rmsNorm_apply hε (f u)
      (Matrix.of fun t j => c u t * f u t j + z u t j)) t) j
    refine h3.trans ?_
    show rmsFactor ε (f u) t * (c u t * f u t j + z u t j)
        - ((∑ l, f u t l * (c u t * f u t l + z u t l)) / (Fintype.card d : ℝ)
          * rmsFactor ε (f u) t ^ 3) * f u t j = _
    have h4 : ∑ l, Skips.rmsNorm ε (f u) t l
          * (c u t * Skips.rmsNorm ε (f u) t l + rmsFactor ε (f u) t * z u t l)
        = rmsFactor ε (f u) t ^ 2 * ∑ l, f u t l * (c u t * f u t l + z u t l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h2]
      ring
    rw [h4, h2, div_eq_mul_inv]
    ring
  simp only [h1]
  have hv := bdd_rmsNorm_mhl hε f t
  have hr := bdd_rmsFactor_mhl hε f t
  exact (((hc t).mul (hv j)).add (hr.mul (hz t j))).sub
    (((BddFam.sum _ fun l => (hv l).mul (((hc t).mul (hv l)).add (hr.mul (hz t l)))).mul
      (BddFam.const _)).mul (hv j))

end Bounded

section Generic

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuously differentiable map of two variables, in the second one. -/
private theorem contDiff_snd_mhl {Φ : V → F → G}
    (h : ContDiff ℝ 1 fun p : V × F => Φ p.1 p.2) (a : V) : ContDiff ℝ 1 (Φ a) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative in the first variable is continuous in the second one. -/
private theorem continuous_fderiv_fst_mhl {Φ : V → F → G}
    (h : ContDiff ℝ 1 fun p : V × F => Φ p.1 p.2) (a η : V) :
    Continuous fun b => fderiv ℝ (fun q => Φ q b) a η := by
  simp only [fun b => fderiv_fst_mhl ((h.differentiable one_ne_zero) (a, b)) η]
  have h1 : Continuous fun b : F => (((a, b), (η, 0)) : (V × F) × (V × F)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have h2 := (h.continuous_fderiv_apply one_ne_zero).comp h1
  exact h2

end Generic

section BoundedData

omit [Fintype T] in
/-- The numbers `û φ̄` are bounded. -/
private theorem bdd_rmsNorm_mul_mhl {εg : ℝ} (hεg : 0 < εg) {c : Type} (φ : Matrix d c ℝ) (t : T)
    (e : c) : BddFam fun u : Matrix T d ℝ => (Skips.rmsNorm εg u * φ) t e := by
  simp only [Matrix.mul_apply]
  exact BddFam.sum _ fun j => (bdd_rmsNorm_mhl hεg id t j).mul (BddFam.const _)

/-- The input `v = N(ā u)` of a layer is bounded. -/
private theorem bdd_layerInput_mhl {ε : ℝ} (hε : 0 < ε) (a : Matrix T d ℝ → T → Fin n → ℝ) :
    ∃ C, ∀ u, ‖layerInput (.rms ε) (a u) u‖ ≤ C :=
  exists_norm_le_mhl fun t j =>
    bdd_rmsNorm_mhl hε (fun u => scaleRows (fun t => ∑ i, a u t i) u) t j

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
  (w : LayerWts κ) (g : Fin L → GateBar n d)

omit [Fintype T] in
/-- The read gates are bounded. -/
private theorem bdd_a_mhl (χ : HiddenNorm L) (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ χ εg w g u).a k t i :=
  ⟨1, fun u => by
    have h : (trueData κ χ εg w g u).a k t i
      = Real.sigmoid ((Skips.rmsNorm (εg k) u * (g k).1) t i) := rfl
    dsimp only
    rw [h, abs_of_pos (Real.sigmoid_pos _)]
    exact (Real.sigmoid_lt_one _).le⟩

omit [Fintype T] in
/-- The write gates are bounded. -/
private theorem bdd_b_mhl (χ : HiddenNorm L) (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ χ εg w g u).b k t i :=
  ⟨2, fun u => by
    have h : (trueData κ χ εg w g u).b k t i
      = 2 * Real.sigmoid ((Skips.rmsNorm (εg k) u * (g k).2.1) t i) := rfl
    dsimp only
    rw [h, abs_of_pos (mul_pos two_pos (Real.sigmoid_pos _))]
    linarith [Real.sigmoid_lt_one ((Skips.rmsNorm (εg k) u * (g k).2.1) t i)]⟩

omit [Fintype T] in
/-- The sums `ā_k` of the read gates are positive. -/
private theorem sum_a_pos_mhl (hn : 1 ≤ n) (χ : HiddenNorm L) (k : Fin L) (t : T)
    (u : Matrix T d ℝ) : 0 < ∑ i, (trueData κ χ εg w g u).a k t i :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.sum_pos (fun _ _ => Real.sigmoid_pos _) Finset.univ_nonempty

omit [Fintype T] in
include hεg in
/-- `1 / ā_k` is bounded: it is a continuous function of the bounded numbers `û φ̄`. -/
private theorem bdd_inv_sum_a_mhl (hn : 1 ≤ n) (χ : HiddenNorm L) (k : Fin L) (t : T) :
    BddFam fun u => (∑ i, (trueData κ χ εg w g u).a k t i)⁻¹ := by
  have hG : Continuous fun z : Matrix Unit (Fin n) ℝ => (∑ i, Real.sigmoid (z () i))⁻¹ := by
    have h1 : Continuous fun z : Matrix Unit (Fin n) ℝ => ∑ i, Real.sigmoid (z () i) :=
      continuous_finsetSum _ fun i _ =>
        _root_.continuous_sigmoid.comp ((continuous_apply i).comp (continuous_apply ()))
    refine h1.inv₀ fun z => ?_
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (Finset.sum_pos (fun _ _ => Real.sigmoid_pos _) Finset.univ_nonempty).ne'
  exact BddFam.comp_continuous hG
    (f := fun u : Matrix T d ℝ => Matrix.of fun _ i => (Skips.rmsNorm (εg k) u * (g k).1) t i)
    (exists_norm_le_mhl fun _ i => bdd_rmsNorm_mul_mhl (hεg k) (g k).1 t i)

include hκ in
/-- A layer is continuously differentiable in its weights and its input together. -/
private theorem contDiff_out_mhl (k : Fin L) :
    ContDiff ℝ 1 (fun p : (κ k).Wt × Matrix T d ℝ => (κ k).out p.1 p.2) :=
  contDiff_iff_contDiffAt.2 fun p => (hκ k p (Set.mem_univ _)).contDiffAt

omit [Fintype T] [Fintype d] in
/-- A continuous map of matrices has bounded entries on bounded points. -/
private theorem bdd_entry_mhl {ι V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    {G : V → Matrix T d ℝ} (hG : Continuous G) {f : ι → V} (hf : ∃ C, ∀ u, ‖f u‖ ≤ C) (t : T)
    (j : d) : BddFam fun u => G (f u) t j :=
  BddFam.comp_continuous ((continuous_apply j).comp ((continuous_apply t).comp hG)) hf

include hκ hε in
/-- The outputs `o_k` of the layers are bounded. -/
private theorem bdd_o_mhl (k : Fin L) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).o k t j :=
  bdd_entry_mhl (contDiff_snd_mhl (contDiff_out_mhl hκ k) (w k)).continuous
    (bdd_layerInput_mhl (hε k.castSucc) fun u => readGate (εg k) (g k) u) t j

include hκ hε in
/-- The derivatives of the layers in their weights are bounded. -/
private theorem bdd_P_mhl (k : Fin L) (q : (κ k).Wt) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).P k q t j :=
  bdd_entry_mhl (continuous_fderiv_fst_mhl (contDiff_out_mhl hκ k) (w k) q)
    (bdd_layerInput_mhl (hε k.castSucc) fun u => readGate (εg k) (g k) u) t j

include hκ hε in
/-- The derivatives of the layers in their inputs are bounded along bounded directions. -/
private theorem bdd_V_mhl (k : Fin L) {z : Matrix T d ℝ → Matrix T d ℝ}
    (hz : ∀ t j, BddFam fun u => z u t j) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).V k (z u) t j := by
  obtain ⟨B, hB⟩ := bdd_layerInput_mhl (T := T) (d := d) (hε k.castSucc)
    fun u => readGate (εg k) (g k) u
  obtain ⟨B', hB'⟩ := exists_norm_le_mhl (f := z) hz
  exact bdd_entry_mhl
    ((contDiff_snd_mhl (contDiff_out_mhl hκ k) (w k)).continuous_fderiv_apply one_ne_zero)
    (f := fun u => (layerInput (.rms (ε k.castSucc)) (readGate (εg k) (g k) u) u, z u))
    ⟨max B B', fun u => max_le_max (hB u) (hB' u)⟩ t j

omit [Fintype T] in
include hεg in
/-- The logits `Ω_k` are bounded. -/
private theorem bdd_logits_mhl (χ : HiddenNorm L) (k : Fin L) (t : T) :
    ∃ C, ∀ u, ‖(trueData κ χ εg w g u).Ω k t‖ ≤ C :=
  exists_norm_le_mhl fun r m => bdd_rmsNorm_mul_mhl (hεg k) (g k).2.2 t (r, m)

omit [Fintype T] in
include hεg in
/-- The mixing matrices are bounded. -/
private theorem bdd_sinkhorn_mhl (χ : HiddenNorm L) (k : Fin L) (t : T) (i m : Fin n) :
    BddFam fun u => sinkhorn ((trueData κ χ εg w g u).Ω k t) i m := by
  have hG : Continuous fun Ω : Matrix (Fin n) (Fin n) ℝ => sinkhorn Ω i m :=
    continuousOn_univ.1 (analytic_entry_mhl analyticOnNhd_sinkhorn i m).continuousOn
  exact BddFam.comp_continuous hG (bdd_logits_mhl hεg w g χ k t)

omit [Fintype T] in
include hεg in
/-- The derivatives of the mixing matrices are bounded along bounded directions. -/
private theorem bdd_fderiv_sinkhorn_mhl (χ : HiddenNorm L) (k : Fin L) (t : T)
    {X : Matrix T d ℝ → Matrix (Fin n) (Fin n) ℝ} (hX : ∀ r m, BddFam fun u => X u r m)
    (i m : Fin n) :
    BddFam fun u => fderiv ℝ sinkhorn ((trueData κ χ εg w g u).Ω k t) (X u) i m := by
  have h1 : ContDiff ℝ 1 (sinkhorn : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    contDiff_iff_contDiffAt.2 fun Ω => (analyticOnNhd_sinkhorn Ω (Set.mem_univ _)).contDiffAt
  have hG : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      fderiv ℝ sinkhorn p.1 p.2 i m :=
    (continuous_apply m).comp ((continuous_apply i).comp
      (h1.continuous_fderiv_apply one_ne_zero))
  obtain ⟨B, hB⟩ := bdd_logits_mhl hεg w g χ k t
  obtain ⟨B', hB'⟩ := exists_norm_le_mhl (f := X) hX
  exact BddFam.comp_continuous hG (f := fun u => ((trueData κ χ εg w g u).Ω k t, X u))
    ⟨max B B', fun u => max_le_max (hB u) (hB' u)⟩

end BoundedData

section BoundedDirections

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
  (w : LayerWts κ) (g : Fin L → GateBar n d)
  (ζ : Fin L → GateIn n d)

include hκ hε hεg in
/-- The changes `Δ_ℓ` are bounded. -/
private theorem bdd_delta_mhl (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).delta ℓ i t j := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact BddFam.const 0
  | succ k ih =>
    have h1 : ∀ u, (trueData κ (.rms ε) εg w g u).delta k.succ i t j
        = ∑ m, sinkhorn ((trueData κ (.rms ε) εg w g u).Ω k t) i m
            * (trueData κ (.rms ε) εg w g u).delta k.castSucc m t j
          + (trueData κ (.rms ε) εg w g u).b k t i * (trueData κ (.rms ε) εg w g u).o k t j :=
      fun u => by
        rw [FirstOrder.delta_succ]
        rfl
    simp only [h1]
    exact (BddFam.sum _ fun m => (bdd_sinkhorn_mhl hεg w g _ k t i m).mul (ih m t j)).add
      ((bdd_b_mhl w g _ k t i).mul (bdd_o_mhl hκ hε w g k t j))

include hκ hε hεg in
/-- The changes of the numbers of a gate are bounded. -/
private theorem bdd_gateDir_mhl {c : Type} (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (k : Fin L)
    (t : T) (e : c) : BddFam fun u =>
      FirstOrder.gateDir (εg k) u ((trueData κ (.rms ε) εg w g u).delta k.castSucc) φd βd t e := by
  have h1 : BddFam fun u => (stackRows ((trueData κ (.rms ε) εg w g u).delta k.castSucc)
      * blockDiff φd) t e := by
    simp only [Matrix.mul_apply]
    exact BddFam.sum _ fun q => (bdd_delta_mhl hκ hε hεg w g k.castSucc q.1 t q.2).mul
      (BddFam.const _)
  exact ((bdd_rmsNorm_mul_mhl (hεg k) _ t e).add (BddFam.const _)).add
    ((bdd_rmsFactor_mhl (hεg k) id t).mul h1)

include hκ hε hεg in
/-- The changes `Γ_ℓ` are bounded. -/
private theorem bdd_gamma_mhl (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).gamma εg u ζ ℓ i t j := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact BddFam.const 0
  | succ k ih =>
    simp only [FirstOrder.gamma_succ, of_apply]
    exact (BddFam.sum _ fun m => (bdd_sinkhorn_mhl hεg w g _ k t i m).mul (ih m t j)).add
      (BddFam.sum _ fun m => (bdd_fderiv_sinkhorn_mhl hεg w g _ k t (fun r m =>
        bdd_gateDir_mhl hκ hε hεg w g (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) k t (r, m))
          i m).mul (bdd_delta_mhl hκ hε hεg w g k.castSucc m t j))

include hκ hε hεg in
/-- The changes `ȧ_k` of the read gates are bounded. -/
private theorem bdd_readDir_mhl (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).readDir εg u ζ k t i :=
  ((bdd_a_mhl w g _ k t i).mul ((BddFam.const 1).sub (bdd_a_mhl w g _ k t i))).mul
    (bdd_gateDir_mhl hκ hε hεg w g _ _ k t i)

include hκ hε hεg in
/-- The changes `ḃ_k` of the write gates are bounded. -/
private theorem bdd_writeDir_mhl (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).writeDir εg u ζ k t i := by
  have h1 : BddFam fun u => (trueData κ (.rms ε) εg w g u).b k t i / 2 := by
    simp only [div_eq_mul_inv]
    exact (bdd_b_mhl w g _ k t i).mul (BddFam.const _)
  exact ((bdd_b_mhl w g _ k t i).mul ((BddFam.const 1).sub h1)).mul
    (bdd_gateDir_mhl hκ hε hεg w g _ _ k t i)

include hκ hε hεg in
/-- The changes `DN(ā_k u)[ǡ_k u + a_k Γ_{k-1}]` of the inputs of the layers are bounded, since
`1 / ā_k` is. -/
private theorem bdd_fderiv_inputDir_mhl (hn : 1 ≤ n) (k : Fin L) (t : T) (j : d) :
    BddFam fun u => fderiv ℝ (Skips.rmsNorm (ε k.castSucc))
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
      ((trueData κ (.rms ε) εg w g u).inputDir εg u ζ k) t j := by
  classical
  have h1 := bdd_fderiv_rmsNorm_mhl (hε k.castSucc)
    (f := fun u => scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
    (z := fun u => Matrix.of fun t j => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i
      * (trueData κ (.rms ε) εg w g u).gamma εg u ζ k.castSucc i t j)
    (c := fun u t => (∑ i, (trueData κ (.rms ε) εg w g u).readDir εg u ζ k t i)
      * (∑ i, (trueData κ (.rms ε) εg w g u).a k t i)⁻¹)
    (fun t => (BddFam.sum _ fun i => bdd_readDir_mhl hκ hε hεg w g ζ k t i).mul
      (bdd_inv_sum_a_mhl hεg w g hn _ k t))
    (fun t j => by
      simp only [of_apply]
      exact BddFam.sum _ fun i => (bdd_a_mhl w g _ k t i).mul
        (bdd_gamma_mhl hκ hε hεg w g ζ k.castSucc i t j)) t j
  -- `ǡ u = (ǡ / ā) (ā u)`
  have h2 : ∀ u, (trueData κ (.rms ε) εg w g u).inputDir εg u ζ k
      = Matrix.of fun t j => ((∑ i, (trueData κ (.rms ε) εg w g u).readDir εg u ζ k t i)
          * (∑ i, (trueData κ (.rms ε) εg w g u).a k t i)⁻¹)
            * scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u t j
          + ∑ i, (trueData κ (.rms ε) εg w g u).a k t i
            * (trueData κ (.rms ε) εg w g u).gamma εg u ζ k.castSucc i t j := by
    intro u
    ext t j
    have h3 := (sum_a_pos_mhl (κ := κ) (εg := εg) w g hn (.rms ε) k t u).ne'
    have h4 : scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u t j
        = (∑ i, (trueData κ (.rms ε) εg w g u).a k t i) * u t j := rfl
    rw [FirstOrder.inputDir, of_apply, of_apply, h4, mul_assoc, inv_mul_cancel_left₀ h3]
  simp only [h2]
  exact h1

include hκ hε hεg in
/-- The terms `Ψ_k` are bounded. -/
private theorem bdd_psiLayer_mhl (hn : 1 ≤ n) (wd : LayerWts κ) (k : Fin L) (t : T) (j : d) :
    BddFam fun u =>
      (trueData κ (.rms ε) εg w g u).psiLayer (.rms ε) εg u k (wd, ζ) t j := by
  have hz : ∀ t j, BddFam fun u => fderiv ℝ (Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
      ((trueData κ (.rms ε) εg w g u).inputDir εg u ζ k) t j :=
    bdd_fderiv_inputDir_mhl hκ hε hεg w g ζ hn k
  have hV := bdd_V_mhl hκ hε (εg := εg) w g k hz t j
  have hP := bdd_P_mhl hκ hε (εg := εg) w g k (wd k) t j
  have hb := BddFam.sum Finset.univ fun i => bdd_b_mhl (κ := κ) (εg := εg) w g (.rms ε) k t i
  have hw := BddFam.sum Finset.univ fun i => bdd_writeDir_mhl hκ hε hεg w g ζ k t i
  have h1 := (hb.mul (hP.add hV)).add (hw.mul (bdd_o_mhl hκ hε (εg := εg) w g k t j))
  exact h1

end BoundedDirections

/-- "The map `Ψ` is bounded, because `û`, `1/ς(u)`, all gates and `1/ā_k` are." The numbers `û` and
`ς(u)` belong to the gates of a layer and have its constant `εg k`; the bound of `Ψ` is the sum of
those of the finitely many `Ψ_k`. -/
theorem psi_trueData_bounded (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hN : χ ≠ .none) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
    (hn : 1 ≤ n) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    ∃ C : ℝ, ∀ u, ‖(trueData κ χ εg w g u).psi χ εg u η‖ ≤ C := by
  cases χ with
  | none => exact absurd rfl hN
  | rms ε =>
    refine exists_norm_le_mhl fun t j => ?_
    simp only [FirstOrder.psi_apply, Matrix.sum_apply]
    exact BddFam.sum _ fun k => bdd_psiLayer_mhl hκ hχ hεg w g η.2 hn η.1 k t j

end HyperLatent
