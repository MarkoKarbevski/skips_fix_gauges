import HyperLatent.Deployed.FirstOrder

/-!
# mHC as deployed with small writes

Paper, Appendix D.2, proof of Theorem 14, the steps "Small writes" and "The end". Every write is `τ`
times itself, the matrices `φ` of all gates have `n` equal blocks, there are no biases, and all
scales are `1`. The components of a direction are `τ⁻¹` times new ones at the weights of the layers
but the writes and at the block sums and the biases of all three gates of a layer, and `τ⁻²` times
new ones at their block differences; those at `E`, `D`, the writes and the block sum and bias of the
gates at the end stay, and the block differences there have the factor `τ⁻¹`. As `τ → 0`, the
derivative of the output converges.

* `stepGateDir`, `stepDir`, `stepEndDir`: the rescaled directions; `smallEnd`: the parameters with
  gates at the end.
* `analyticOnNhd_mhcFamWith`, `analyticOnNhd_mhcEndFam`: the networks are analytic in their
  parameters.
* `tendsto_fderiv_mhcFamWith`: with the sum of the streams at the end the limit is the expression of
  Lemma 7 with `m = n` and `Ψ = 𝟏^⊤ Γ_L`.
* `tendsto_fderiv_mhcEndFam`: with gates at the end the limit is `gateEndExpr`.

**The limit without negative powers of `τ`.** Move the parameters by `τ σ` times the rescaled
direction. For `τ ≠ 0` the hidden states are then `𝟏 u + τ δ_ℓ(τ, σ)` with `u = x (E + τ σ Ė)`, and
`δ_ℓ` follows a recursion that also makes sense at `τ = 0` and is analytic in `(τ, σ)`. So
`τ⁻¹ ∂_σ h_ℓ = 𝟏 x Ė + ∂_σ δ_ℓ(τ, 0)` converges to `𝟏 x Ė + ∂_σ δ_ℓ(0, 0)`, and
`∂_σ δ_ℓ(0, 0) = Γ_ℓ`.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The rescaled direction at the connection parameters of a layer:** `τ⁻¹` at the block sums and
the biases of all three gates, and `τ⁻²` at their block differences. -/
noncomputable def stepGateDir (n : ℕ) (d : Type) [Fintype d] (τ : ℝ) :
    GateIn n d →ₗ[ℝ] GateIn n d where
  toFun ζ := ((τ⁻¹ • blockConst n (blockSum ζ.1.1) + (τ⁻¹) ^ 2 • blockDiff ζ.1.1,
      τ⁻¹ • ζ.1.2.1, ζ.1.2.2),
    (τ⁻¹ • blockConst n (blockSum ζ.2.1.1) + (τ⁻¹) ^ 2 • blockDiff ζ.2.1.1,
      τ⁻¹ • ζ.2.1.2.1, ζ.2.1.2.2),
    (τ⁻¹ • blockConst n (blockSum ζ.2.2.1) + (τ⁻¹) ^ 2 • blockDiff ζ.2.2.1,
      τ⁻¹ • ζ.2.2.2.1, ζ.2.2.2.2))
  map_add' ζ ζ' := by
    simp only [Prod.fst_add, Prod.snd_add, blockSum_add, blockDiff_add, blockConst_add, smul_add,
      Prod.mk_add_mk, add_add_add_comm]
  map_smul' r ζ := by
    simp only [Prod.smul_fst, Prod.smul_snd, blockSum_smul, blockDiff_smul, blockConst_smul,
      smul_add, Prod.smul_mk, RingHom.id_apply, smul_comm r]

/-- For `τ ≠ 0` the rescaling is injective. -/
theorem stepGateDir_injective (n : ℕ) (d : Type) [Fintype d] {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (stepGateDir n d τ) := by
  have h1 : τ⁻¹ ≠ 0 := inv_ne_zero hτ
  have h2 : (τ⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  intro ζ ζ' h
  exact Prod.ext
    (Prod.ext (blocks_injective_mhl h1 h2 (congrArg (fun ζ => ζ.1.1) h))
      (Prod.ext (smul_right_injective _ h1 (congrArg (fun ζ => ζ.1.2.1) h))
        (congrArg (fun ζ => ζ.1.2.2) h)))
    (Prod.ext
      (Prod.ext (blocks_injective_mhl h1 h2 (congrArg (fun ζ => ζ.2.1.1) h))
        (Prod.ext (smul_right_injective _ h1 (congrArg (fun ζ => ζ.2.1.2.1) h))
          (congrArg (fun ζ => ζ.2.1.2.2) h)))
      (Prod.ext (blocks_injective_mhl h1 h2 (congrArg (fun ζ => ζ.2.2.1) h))
        (Prod.ext (smul_right_injective _ h1 (congrArg (fun ζ => ζ.2.2.2.1) h))
          (congrArg (fun ζ => ζ.2.2.2.2) h))))

/-- **The rescaled direction** of all parameters, with the sum of the streams at the end. -/
noncomputable def stepDir (κ : Fin L → LayerSpec T d) (n : ℕ) (τ : ℝ) :
    (Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d)) × Matrix d dOut ℝ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) where
  toFun η := (η.1, (fun ℓ => (τ⁻¹ • (η.2.1.1 ℓ).1, (η.2.1.1 ℓ).2),
    fun ℓ => stepGateDir n d τ (η.2.1.2 ℓ)), η.2.2)
  map_add' η η' := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) rfl)
    · exact smul_add _ _ _
    · exact (stepGateDir n d τ).map_add _ _
  map_smul' r η := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) rfl)
    · exact smul_comm _ _ _
    · exact (stepGateDir n d τ).map_smul _ _

omit [Fintype T] in
/-- For `τ ≠ 0` the rescaling is injective at the weights of the layers and their connections. -/
private theorem mid_injective_dl (κ : Fin L → LayerSpec T d) {τ : ℝ} (hτ : τ ≠ 0)
    {m m' : LayerWts κ × (Fin L → GateIn n d)}
    (hw : ∀ ℓ, (τ⁻¹ • (m.1 ℓ).1, (m.1 ℓ).2) = (τ⁻¹ • (m'.1 ℓ).1, (m'.1 ℓ).2))
    (hζ : ∀ ℓ, stepGateDir n d τ (m.2 ℓ) = stepGateDir n d τ (m'.2 ℓ)) : m = m' :=
  Prod.ext (funext fun ℓ => Prod.ext
      (smul_right_injective _ (inv_ne_zero hτ) (Prod.ext_iff.1 (hw ℓ)).1) (Prod.ext_iff.1 (hw ℓ)).2)
    (funext fun ℓ => stepGateDir_injective n d hτ (hζ ℓ))

omit [Fintype T] in
/-- For `τ ≠ 0` the rescaling of all directions is injective. -/
theorem stepDir_injective (κ : Fin L → LayerSpec T d) (n : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (stepDir (dIn := dIn) (dOut := dOut) κ n τ) := by
  rintro ⟨E, m, D⟩ ⟨E', m', D'⟩ h
  have hE : E = E' := congrArg Prod.fst h
  have hD : D = D' := congrArg (fun p => p.2.2) h
  have hm : m = m' := mid_injective_dl κ hτ
    (fun ℓ => congrFun (congrArg (fun p => p.2.1.1) h) ℓ)
    (fun ℓ => congrFun (congrArg (fun p => p.2.1.2) h) ℓ)
  rw [hE, hD, hm]

/-- The parameters of mHC with gates at the end, with the writes `τ W_write^ℓ`, the connection
parameters `gatePoint (g ℓ)`, and gates at the end with the `n` equal blocks `φ̄ / n`, no bias and
the scale `1`. -/
noncomputable def smallEnd (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (g : Fin L → GateBar n d) (φ : Matrix d (Fin n) ℝ) (D : Matrix d dOut ℝ) (τ : ℝ) :
    NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) :=
  (E, ((fun ℓ => ((w ℓ).1, τ • (w ℓ).2), fun ℓ => gatePoint (g ℓ)), (blockConst n φ, 0, 1)), D)

/-- The directions of all parameters of mHC with gates at the end but the scale `α` of the gates at
the end. At the matrix `φ` of these gates a direction is given by its block sum and by its block
differences, then comes the bias. -/
abbrev EndDirs (κ : Fin L → LayerSpec T d) (n : ℕ) (dIn dOut : Type) : Type :=
  Matrix dIn d ℝ × ((LayerWts κ × (Fin L → GateIn n d))
    × (Matrix d (Fin n) ℝ × blockDiffs n d (Fin n) × (Fin n → ℝ))) × Matrix d dOut ℝ

/-- **The rescaled direction** of all parameters, with gates at the end. -/
noncomputable def stepEndDir (κ : Fin L → LayerSpec T d) (n : ℕ) (τ : ℝ) :
    EndDirs κ n dIn dOut →ₗ[ℝ]
      NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) where
  toFun η := (η.1, ((fun ℓ => (τ⁻¹ • (η.2.1.1.1 ℓ).1, (η.2.1.1.1 ℓ).2),
    fun ℓ => stepGateDir n d τ (η.2.1.1.2 ℓ)),
    (blockConst n η.2.1.2.1 + τ⁻¹ • (η.2.1.2.2.1 : Matrix (Fin n × d) (Fin n) ℝ),
      η.2.1.2.2.2, 0)), η.2.2)
  map_add' η η' := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) (Prod.ext ?_ (Prod.ext rfl (add_zero (0 : ℝ)).symm))) rfl)
    · exact smul_add _ _ _
    · exact (stepGateDir n d τ).map_add _ _
    · show blockConst n (η.2.1.2.1 + η'.2.1.2.1) + τ⁻¹ • ((η.2.1.2.2.1 : Matrix _ _ ℝ)
        + (η'.2.1.2.2.1 : Matrix _ _ ℝ)) = _
      rw [blockConst_add, smul_add, add_add_add_comm]
      rfl
  map_smul' r η := by
    refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun ℓ => ?_)) (Prod.ext ?_ (Prod.ext rfl (smul_zero r).symm))) rfl)
    · exact smul_comm _ _ _
    · exact (stepGateDir n d τ).map_smul _ _
    · show blockConst n (r • η.2.1.2.1) + τ⁻¹ • (r • (η.2.1.2.2.1 : Matrix _ _ ℝ)) = _
      rw [blockConst_smul, smul_comm τ⁻¹ r, ← smul_add]
      rfl

omit [Fintype d] in
/-- The blocks of `blockConst n φ` add up to `φ`. -/
private theorem blockSum_blockConst_dl {c : Type} (hn : 1 ≤ n) (φ : Matrix d c ℝ) :
    blockSum (blockConst n φ) = φ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  ext j e
  simp only [blockSum, blockConst, of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn']

omit [Fintype T] in
/-- For `τ ≠ 0` the rescaling of the directions with gates at the end is injective. -/
theorem stepEndDir_injective (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (stepEndDir (dIn := dIn) (dOut := dOut) κ n τ) := by
  rintro ⟨E, ⟨m, φ, ψ, β⟩, D⟩ ⟨E', ⟨m', φ', ψ', β'⟩, D'⟩ h
  have hE : E = E' := congrArg Prod.fst h
  have hD : D = D' := congrArg (fun p => p.2.2) h
  have hm : m = m' := mid_injective_dl κ hτ
    (fun ℓ => congrFun (congrArg (fun p => p.2.1.1.1) h) ℓ)
    (fun ℓ => congrFun (congrArg (fun p => p.2.1.1.2) h) ℓ)
  have hβ : β = β' := congrArg (fun p => p.2.1.2.2.1) h
  have hφψ : blockConst n φ + τ⁻¹ • (ψ : Matrix (Fin n × d) (Fin n) ℝ)
      = blockConst n φ' + τ⁻¹ • (ψ' : Matrix (Fin n × d) (Fin n) ℝ) :=
    congrArg (fun p => p.2.1.2.1) h
  -- the sums of the blocks: those of `ψ` add up to zero
  have hs : ∀ (φ : Matrix d (Fin n) ℝ) (ψ : blockDiffs n d (Fin n)),
      blockSum (blockConst n φ + τ⁻¹ • (ψ : Matrix (Fin n × d) (Fin n) ℝ)) = φ := by
    intro φ ψ
    have h0 : blockSum (ψ : Matrix (Fin n × d) (Fin n) ℝ) = 0 := ψ.2
    rw [blockSum_add, blockSum_smul, h0, smul_zero, add_zero, blockSum_blockConst_dl hn]
  have hφ : φ = φ' := by rw [← hs φ ψ, hφψ, hs]
  rw [hφ, add_right_inj] at hφψ
  have hψ : ψ = ψ' := Subtype.ext (smul_right_injective _ (inv_ne_zero hτ) hφψ)
  rw [hE, hD, hm, hβ, hφ, hψ]

/-! ### The networks are analytic in their parameters -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The first component of an analytic map is analytic. -/
private theorem analytic_fst_dl {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P → F × G} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun θ => (f θ).1) Set.univ :=
  analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)

/-- The second component of an analytic map is analytic. -/
private theorem analytic_snd_dl {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P → F × G} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun θ => (f θ).2) Set.univ :=
  analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)

/-- The mixing matrix `S(Ω)` depends analytically on parameters. -/
private theorem analytic_mix_dl (M : MixMap n) {Ω : P → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ r m, AnalyticOnNhd ℝ (fun p => Ω p r m) Set.univ) (r m : Fin n) :
    AnalyticOnNhd ℝ (fun p => M.S (Ω p) r m) Set.univ :=
  analytic_entry_mhl (M.analytic.comp (analytic_of_entries_mhl h) (Set.mapsTo_univ _ _)) r m

/-- **The hidden states depend analytically on parameters,** all streams at every place. -/
private theorem analytic_mhcHidden_dl (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
    {m : P → LayerWts κ × (Fin L → GateIn n d)} (hm : AnalyticOnNhd ℝ m Set.univ)
    {u : P → Matrix T d ℝ} (hu : AnalyticOnNhd ℝ u Set.univ) (ℓ : Fin (L + 1)) (i : Fin n) (t : T)
    (j : d) :
    AnalyticOnNhd ℝ (fun p => mhcHidden M.S κ χ εg (m p) (u p) ℓ i t j) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p => (m p).1 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analytic_fst_dl hm) ℓ
  have hg : ∀ ℓ, AnalyticOnNhd ℝ (fun p => (m p).2 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analytic_snd_dl hm) ℓ
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact analytic_entry_mhl hu t j
  | succ ℓ ih =>
    simp only [mhcHidden, streamHidden_succ]
    simp only [mhcHidden] at ih
    have hpre := analytic_fst_dl (hg ℓ)
    have hpost := analytic_fst_dl (analytic_snd_dl (hg ℓ))
    have hres := analytic_snd_dl (analytic_snd_dl (hg ℓ))
    have ha : ∀ t i, AnalyticOnNhd ℝ (fun p => (mhcConnWith M.S (εg ℓ) ((m p).2 ℓ)
        (streamHidden (lyr κ (m p).1) χ.map (fun ℓ h => mhcConnWith M.S (εg ℓ) ((m p).2 ℓ) h)
          (u p) ℓ.castSucc)).a t i) Set.univ := fun t i =>
      (((analytic_snd_dl (analytic_snd_dl hpre)).mul (analytic_gate_mhl (hεg ℓ) ih
        (fun q e => analytic_entry_mhl (analytic_fst_dl hpre) q e) t i)).add
        (analyticOnNhd_pi_iff.1 (analytic_fst_dl (analytic_snd_dl hpre)) i)).sigmoid
    refine analytic_step_mhl (fun t r m => analytic_mix_dl M (fun r m => ?_) r m)
      (fun t i => ?_) ih (analytic_out_mhl (hκ ℓ) (hχ ℓ.castSucc) (hw ℓ) ha ih) i t j
    · exact ((analytic_snd_dl (analytic_snd_dl hres)).mul (analytic_gate_mhl (hεg ℓ) ih
        (fun q e => analytic_entry_mhl (analytic_fst_dl hres) q e) t (r, m))).add
        (analytic_entry_mhl (analytic_fst_dl (analytic_snd_dl hres)) r m)
    · exact analyticOnNhd_const.mul (((analytic_snd_dl (analytic_snd_dl hpost)).mul
        (analytic_gate_mhl (hεg ℓ) ih
          (fun q e => analytic_entry_mhl (analytic_fst_dl hpost) q e) t i)).add
        (analyticOnNhd_pi_iff.1 (analytic_fst_dl (analytic_snd_dl hpost)) i)).sigmoid

end Analytic

/-- **mHC with a mixing map and the sum of the streams at the end is analytic in its parameters,**
for every input. -/
theorem analyticOnNhd_mhcFamWith (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) =>
      mhcFamWith M.S κ χ εg θ x) Set.univ := by
  set Θ := NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) with hΘ
  -- the components of the parameters
  have hE : AnalyticOnNhd ℝ (fun θ : Θ => θ.1) Set.univ := analyticOnNhd_fst
  have hD : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.2) Set.univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hmid : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1) Set.univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  -- the hidden states, their sum, the normalization of the readout and the readout
  have hh := analytic_mhcHidden_dl M κ hκ hχ hεg hmid
    (Skips.analyticOnNhd_matrix_mul (analyticOnNhd_const (v := x)) hE) (Fin.last L)
  have hs : AnalyticOnNhd ℝ (fun θ : Θ => ∑ i, mhcHidden M.S κ χ εg θ.2.1 (x * θ.1) (Fin.last L) i)
      Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => analytic_of_entries_mhl (hh i)
  exact Skips.analyticOnNhd_matrix_mul ((analytic_map_mhl (hχ (Fin.last L))).comp hs
    (Set.mapsTo_univ _ _)) hD

/-- **mHC with a mixing map and gates at the end is analytic in its parameters,** for every
input. -/
theorem analyticOnNhd_mhcEndFam (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) {εe : ℝ} (hεe : 0 < εe)
    (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) =>
        mhcEndFam M.S κ χ εg εe θ x) Set.univ := by
  set Θ := NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) with hΘ
  -- the components of the parameters
  have hE : AnalyticOnNhd ℝ (fun θ : Θ => θ.1) Set.univ := analyticOnNhd_fst
  have hD : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.2) Set.univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hmid : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1) Set.univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hend : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1.2) Set.univ := analytic_snd_dl hmid
  -- the hidden states and the gates at the end
  have hh := analytic_mhcHidden_dl M κ hκ hχ hεg (analytic_fst_dl hmid)
    (Skips.analyticOnNhd_matrix_mul (analyticOnNhd_const (v := x)) hE) (Fin.last L)
  have hc : ∀ t i, AnalyticOnNhd ℝ (fun θ : Θ => endGate εe θ.2.1.2
      (mhcHidden M.S κ χ εg θ.2.1.1 (x * θ.1) (Fin.last L)) t i) Set.univ := fun t i =>
    (((analytic_snd_dl (analytic_snd_dl hend)).mul (analytic_gate_mhl hεe hh
      (fun q e => analytic_entry_mhl (analytic_fst_dl hend) q e) t i)).add
      (analyticOnNhd_pi_iff.1 (analytic_fst_dl (analytic_snd_dl hend)) i)).sigmoid
  have hs : AnalyticOnNhd ℝ (fun θ : Θ => combine (endGate εe θ.2.1.2
      (mhcHidden M.S κ χ εg θ.2.1.1 (x * θ.1) (Fin.last L)))
        (mhcHidden M.S κ χ εg θ.2.1.1 (x * θ.1) (Fin.last L))) Set.univ :=
    analytic_of_entries_mhl fun t j =>
      Finset.analyticOnNhd_fun_sum Finset.univ fun i _ => (hc t i).mul (hh i t j)
  exact Skips.analyticOnNhd_matrix_mul ((analytic_map_mhl (hχ (Fin.last L))).comp hs
    (Set.mapsTo_univ _ _)) hD

/-! ### The hidden states in the variables `τ` and `σ` -/

/-- The numbers of a gate in the variables `τ` and `σ`, at the streams `u + τ δ_i`, when `τ σ` times
the rescaled direction is added to the parameters. The block differences would have the factor
`τ⁻¹ σ`, and they see `τ δ`, so no negative power of `τ` is left. -/
private noncomputable def stepVal_dl (εg : ℝ) {c : Type} (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) (p : ℝ × ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) : ℝ :=
  (1 + p.1 * p.2 * αd) * ((gateState εg (fun i => u + p.1 • δ i)
        * (blockConst n φ + p.2 • blockConst n (blockSum φd))) t e
      + p.2 * (rmsFactor εg (stackRows fun i => u + p.1 • δ i) t
        * (stackRows δ * blockDiff φd) t e))
    + p.2 * βd e

/-- The connections of a layer in the variables `τ` and `σ`. -/
private noncomputable def stepConn_dl (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (εg : ℝ) (g : GateBar n d) (ζ : GateIn n d) (p : ℝ × ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) : Connections T n where
  a t i := Real.sigmoid (stepVal_dl εg g.1 ζ.1.1 ζ.1.2.1 ζ.1.2.2 p u δ t i)
  A t := S (Matrix.of fun r m =>
    stepVal_dl εg g.2.2 ζ.2.2.1 (fun e => ζ.2.2.2.1 e.1 e.2) ζ.2.2.2.2 p u δ t (r, m))
  b t i := 2 * Real.sigmoid (stepVal_dl εg g.2.1 ζ.2.1.1 ζ.2.1.2.1 ζ.2.1.2.2 p u δ t i)

omit [Fintype T] in
/-- The numbers of a gate of the network are those of `stepVal_dl`, for `τ ≠ 0`. -/
private theorem gate_eq_stepVal_dl {c : Type} (εg : ℝ) (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (u : Matrix T d ℝ) (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) :
    (1 + τ * σ * αd) * (gateState εg (fun i => u + τ • δ i) * (blockConst n φ
        + (τ * σ) • (τ⁻¹ • blockConst n (blockSum φd) + (τ⁻¹) ^ 2 • blockDiff φd))) t e
      + (0 + τ * σ * (τ⁻¹ * βd e)) = stepVal_dl εg φ φd βd αd (τ, σ) u δ t e := by
  have h1 : τ * σ * τ⁻¹ = σ := by field_simp
  have h2 : τ * σ * (τ⁻¹) ^ 2 = σ * τ⁻¹ := by field_simp
  -- the block differences see only `τ δ`
  have h3 : (gateState εg (fun i => u + τ • δ i) * ((σ * τ⁻¹) • blockDiff φd)) t e
      = σ * (rmsFactor εg (stackRows fun i => u + τ • δ i) t
        * (stackRows δ * blockDiff φd) t e) := by
    rw [Matrix.mul_smul, Matrix.smul_apply, gateState_mul_mhl, stackRows_mul_blockDiff_mhl,
      smul_eq_mul]
    field_simp
  rw [stepVal_dl, smul_add, smul_smul, smul_smul, h1, h2, zero_add, ← mul_assoc, h1, ← add_assoc,
    Matrix.mul_add, Matrix.add_apply, h3]

omit [Fintype T] in
/-- **For `τ ≠ 0` the connections of the network,** at the parameters `gatePoint g` moved by `τ σ`
times the rescaled direction and at the streams `u + τ δ_i`, are those of `stepConn_dl`. -/
private theorem mhcConnWith_eq_dl (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (εg : ℝ) (g : GateBar n d) (ζ : GateIn n d) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) :
    mhcConnWith S εg (gatePoint g + (τ * σ) • stepGateDir n d τ ζ) (fun i => u + τ • δ i)
      = stepConn_dl S εg g ζ (τ, σ) u δ := by
  have ha := gate_eq_stepVal_dl εg g.1 ζ.1.1 ζ.1.2.1 ζ.1.2.2 hτ σ u δ
  have hb := gate_eq_stepVal_dl εg g.2.1 ζ.2.1.1 ζ.2.1.2.1 ζ.2.1.2.2 hτ σ u δ
  have hA := gate_eq_stepVal_dl εg g.2.2 ζ.2.2.1 (fun e => ζ.2.2.2.1 e.1 e.2) ζ.2.2.2.2 hτ σ u δ
  simp only [stepConn_dl, ← ha, ← hb, ← hA]
  rfl

section Rescaled

variable (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
  (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d))

/-- The weights of the layers and the connection parameters of `smallMhc`. -/
private noncomputable def smallMid_dl (τ : ℝ) : LayerWts κ × (Fin L → GateIn n d) :=
  (fun ℓ => ((w ℓ).1, τ • (w ℓ).2), fun ℓ => gatePoint (g ℓ))

/-- The rescaled direction at the weights of the layers and at the connection parameters. -/
private noncomputable def stepMid_dl (τ : ℝ) : LayerWts κ × (Fin L → GateIn n d) :=
  (fun ℓ => (τ⁻¹ • (m.1 ℓ).1, (m.1 ℓ).2), fun ℓ => stepGateDir n d τ (m.2 ℓ))

/-- The first state `u = x (E + τ σ Ė)`. -/
private def stepIn_dl (p : ℝ × ℝ) : Matrix T d ℝ := x * (E + (p.1 * p.2) • Ed)

/-- The output of the layer `k` in the variables `τ` and `σ`, without the factor `τ` of its write,
when the streams are `u + τ δ_i`. -/
private noncomputable def stepOut_dl (p : ℝ × ℝ) (k : Fin L) (δ : Fin n → Matrix T d ℝ) :
    Matrix T d ℝ :=
  (κ k).out (w k + p.2 • m.1 k)
    ((χ k.castSucc).map ((stepConn_dl S (εg k) (g k) (m.2 k) p (stepIn_dl x E Ed p) δ).read
      fun i => stepIn_dl x E Ed p + p.1 • δ i))

/-- **The rescaled hidden states** `δ_ℓ = (h_ℓ - 𝟏 u) / τ` in the variables `τ` and `σ`, by a
recursion without negative powers of `τ`. -/
private noncomputable def stepState_dl (p : ℝ × ℝ) : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k δ => (stepConn_dl S (εg k) (g k) (m.2 k) p (stepIn_dl x E Ed p) δ).step δ
    (stepOut_dl S κ χ εg x E Ed w g m p k δ)

omit [Fintype T] in
/-- The recursion of the rescaled hidden states. -/
private theorem stepState_succ_dl (p : ℝ × ℝ) (k : Fin L) :
    stepState_dl S κ χ εg x E Ed w g m p k.succ
      = (stepConn_dl S (εg k) (g k) (m.2 k) p (stepIn_dl x E Ed p)
          (stepState_dl S κ χ εg x E Ed w g m p k.castSucc)).step
        (stepState_dl S κ χ εg x E Ed w g m p k.castSucc)
        (stepOut_dl S κ χ εg x E Ed w g m p k
          (stepState_dl S κ χ εg x E Ed w g m p k.castSucc)) := by
  simp only [stepState_dl, Fin.induction_succ]

omit [Fintype T] in
/-- **For `τ ≠ 0` the hidden states of the network,** at the parameters moved by `τ σ` times the
rescaled direction, are `u + τ δ_ℓ`. -/
private theorem mhcHidden_eq_dl (hS : ∀ Ω i, ∑ j, S Ω i j = 1) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (ℓ : Fin (L + 1)) :
    mhcHidden S κ χ εg (smallMid_dl κ w g τ + (τ * σ) • stepMid_dl κ m τ)
        (stepIn_dl x E Ed (τ, σ)) ℓ
      = fun i => stepIn_dl x E Ed (τ, σ) + τ • stepState_dl S κ χ εg x E Ed w g m (τ, σ) ℓ i := by
  induction ℓ using Fin.induction with
  | zero =>
    funext i
    show stepIn_dl x E Ed (τ, σ) = stepIn_dl x E Ed (τ, σ) + τ • (0 : Matrix T d ℝ)
    rw [smul_zero, add_zero]
  | succ k ih =>
    -- the output of the layer has the factor `τ` of its write
    have h1 : τ * σ * τ⁻¹ = σ := by field_simp
    have hout : ∀ v, lyr κ (smallMid_dl κ w g τ + (τ * σ) • stepMid_dl κ m τ).1 k v
        = τ • (κ k).out (w k + σ • m.1 k) v := by
      intro v
      show (κ k).f ((w k).1 + (τ * σ) • τ⁻¹ • (m.1 k).1) v
          * (τ • (w k).2 + (τ * σ) • (m.1 k).2)
        = τ • ((κ k).f ((w k).1 + σ • (m.1 k).1) v * ((w k).2 + σ • (m.1 k).2))
      rw [smul_smul, h1, ← Matrix.mul_smul, smul_add, smul_smul]
    have hconn : mhcConnWith S (εg k) ((smallMid_dl κ w g τ + (τ * σ) • stepMid_dl κ m τ).2 k)
        (fun i => stepIn_dl x E Ed (τ, σ)
          + τ • stepState_dl S κ χ εg x E Ed w g m (τ, σ) k.castSucc i)
        = stepConn_dl S (εg k) (g k) (m.2 k) (τ, σ) (stepIn_dl x E Ed (τ, σ))
          (stepState_dl S κ χ εg x E Ed w g m (τ, σ) k.castSucc) :=
      mhcConnWith_eq_dl S (εg k) (g k) (m.2 k) hτ σ _ _
    rw [mhcHidden] at ih ⊢
    rw [streamHidden_succ, ih, hout, hconn, step_add_smul_mhl (fun t i => hS _ i),
      stepState_succ_dl]
    rfl

end Rescaled

/-! ### Analytic dependence on `τ` and `σ` -/

omit [Fintype T] in
/-- The numbers of a gate are analytic in `τ`, `σ` where the streams are. -/
private theorem analytic_stepVal_dl {c : Type} {εg : ℝ} (hεg : 0 < εg) (φ : Matrix d c ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ) {u : ℝ × ℝ → Matrix T d ℝ}
    (hu : ∀ t j, AnalyticOnNhd ℝ (fun p => u p t j) Set.univ)
    {δ : ℝ × ℝ → Fin n → Matrix T d ℝ}
    (hδ : ∀ i t j, AnalyticOnNhd ℝ (fun p => δ p i t j) Set.univ) (t : T) (e : c) :
    AnalyticOnNhd ℝ (fun p => stepVal_dl εg φ φd βd αd p (u p) (δ p) t e) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.1) Set.univ := analyticOnNhd_fst
  have h2 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => p.2) Set.univ := analyticOnNhd_snd
  have hh : ∀ i t j, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (u p + p.1 • δ p i) t j) Set.univ :=
    fun i t j => (hu t j).add (h1.mul (hδ i t j))
  have hφ : ∀ q e, AnalyticOnNhd ℝ (fun p : ℝ × ℝ => (blockConst n φ
      + p.2 • blockConst n (blockSum φd)) q e) Set.univ :=
    fun q e => analyticOnNhd_const.add (h2.mul analyticOnNhd_const)
  have hs : AnalyticOnNhd ℝ (fun p => (stackRows (δ p) * blockDiff φd) t e) Set.univ := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun q _ => (hδ q.1 t q.2).mul analyticOnNhd_const
  exact ((analyticOnNhd_const.add ((h1.mul h2).mul analyticOnNhd_const)).mul
    ((analytic_gate_mhl hεg hh hφ t e).add (h2.mul ((analytic_rmsFactor_mhl hεg
      (u := fun p => stackRows fun i => u p + p.1 • δ p i) fun q => hh q.1 t q.2).mul hs)))).add
    (h2.mul analyticOnNhd_const)

omit [Fintype T] [Fintype d] in
/-- The first state is analytic in `τ`, `σ`. -/
private theorem analytic_stepIn_dl (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => stepIn_dl x E Ed p t j) Set.univ := by
  simp only [stepIn_dl, Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun q _ => analyticOnNhd_const.mul
    (analyticOnNhd_const.add ((analyticOnNhd_fst.mul analyticOnNhd_snd).mul analyticOnNhd_const))

section Rescaled

variable (M : MixMap n) {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d))

include hκ hχ hεg in
/-- **The rescaled hidden states are analytic in `τ`, `σ`,** also at `τ = 0`. -/
private theorem analytic_stepState_dl (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    AnalyticOnNhd ℝ (fun p => stepState_dl M.S κ χ εg x E Ed w g m p ℓ i t j) Set.univ := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    simp only [stepState_succ_dl]
    have hu := analytic_stepIn_dl x E Ed
    have hq : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => w k + p.2 • m.1 k) Set.univ :=
      analyticOnNhd_const.add (analyticOnNhd_snd.smul analyticOnNhd_const)
    exact analytic_step_mhl
      (fun t r m' => analytic_mix_dl M (fun r m' => analytic_stepVal_dl (hεg k) (g k).2.2
        (m.2 k).2.2.1 (fun e => (m.2 k).2.2.2.1 e.1 e.2) _ hu ih t (r, m')) r m')
      (fun t i => analyticOnNhd_const.mul (analytic_stepVal_dl (hεg k) _ _ _ _
        hu ih t i).sigmoid) ih
      (analytic_out_mhl (hκ k) (hχ k.castSucc) hq
        (c := fun p => stepConn_dl M.S (εg k) (g k) (m.2 k) p (stepIn_dl x E Ed p)
          (stepState_dl M.S κ χ εg x E Ed w g m p k.castSucc))
        (h := fun p i => stepIn_dl x E Ed p
          + p.1 • stepState_dl M.S κ χ εg x E Ed w g m p k.castSucc i)
        (fun t i => (analytic_stepVal_dl (hεg k) _ _ _ _ hu ih t i).sigmoid)
        (fun i t j => (hu t j).add (analyticOnNhd_fst.mul (ih i t j)))) i t j

end Rescaled

/-! ### The values and the derivatives at `τ = 0` -/

section Gate

variable {c : Type} (φ : Matrix d c ℝ) (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (αd : ℝ)

omit [Fintype T] in
/-- At `τ = 0` the numbers of a gate are `û φ̄`, plus `σ` times their change. -/
private theorem stepVal_zero_dl (hn : 1 ≤ n) (εg σ : ℝ) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) (t : T) (e : c) :
    stepVal_dl εg φ φd βd αd (0, σ) u δ t e
      = (Skips.rmsNorm εg u * φ) t e + σ * FirstOrder.gateDir εg u δ φd βd t e := by
  simp only [stepVal_dl, of_apply, FirstOrder.gateDir, zero_smul, add_zero, zero_mul, one_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    gateState_mul_blockConst_mhl hn, rmsFactor_stackRows_mhl hn]
  ring

omit [Fintype T] in
/-- **The derivative of the numbers of a gate in `σ`,** at `τ = 0`. -/
private theorem hasDerivAt_stepVal_dl (hn : 1 ≤ n) (εg : ℝ) (u : Matrix T d ℝ)
    {δ : ℝ → Fin n → Matrix T d ℝ} (hδ : ∀ i t j, DifferentiableAt ℝ (fun σ => δ σ i t j) 0)
    (t : T) (e : c) :
    HasDerivAt (fun σ => stepVal_dl εg φ φd βd αd (0, σ) u (δ σ) t e)
      (FirstOrder.gateDir εg u (δ 0) φd βd t e) 0 := by
  simp only [stepVal_zero_dl _ _ _ _ hn]
  have h2 : DifferentiableAt ℝ (fun σ => FirstOrder.gateDir εg u (δ σ) φd βd t e) 0 := by
    have h3 : DifferentiableAt ℝ (fun σ => (stackRows (δ σ) * blockDiff φd) t e) 0 := by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun q _ => (hδ q.1 t q.2).mul_const _
    exact (h3.const_mul _).const_add _
  exact hasDerivAt_add_mul_mhl (hasDerivAt_const (0 : ℝ) _) h2

end Gate

section Rescaled

variable (M : MixMap n) {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hn : 1 ≤ n) (x : Matrix T dIn ℝ)
  (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d)) (u : Matrix T d ℝ)

omit [Fintype T] [Fintype d] in
/-- The first state at `τ = 0`. -/
private theorem stepIn_zero_dl (σ : ℝ) : stepIn_dl x E Ed (0, σ) = x * E := by
  simp only [stepIn_dl, zero_mul, zero_smul, add_zero]

section Layer

variable {δ : ℝ → Fin n → Matrix T d ℝ} (k : Fin L)
  (hδ0 : δ 0 = (trueData κ χ εg w g u).state M.S k.castSucc)
  (hδ : ∀ i t j, DifferentiableAt ℝ (fun σ => δ σ i t j) 0)

omit [Fintype T] in
include hn hδ0 hδ in
/-- **The derivative of the read gates in `σ`,** at `τ = 0`: `ȧ_k`. -/
private theorem hasDerivAt_a_dl (t : T) (i : Fin n) :
    HasDerivAt (fun σ => (stepConn_dl M.S (εg k) (g k) (m.2 k) (0, σ) u (δ σ)).a t i)
      ((trueData κ χ εg w g u).readMove M.S εg u m.2 k t i) 0 := by
  have h1 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hasDerivAt_stepVal_dl (g k).1
    (m.2 k).1.1 (m.2 k).1.2.1 (m.2 k).1.2.2 hn (εg k) u hδ t i)
  rw [stepVal_zero_dl _ _ _ _ hn, zero_mul, add_zero, hδ0] at h1
  exact h1

omit [Fintype T] in
include hn hδ0 hδ in
/-- **The derivative of the write gates in `σ`,** at `τ = 0`: `ḃ_k`. -/
private theorem hasDerivAt_b_dl (t : T) (i : Fin n) :
    HasDerivAt (fun σ => (stepConn_dl M.S (εg k) (g k) (m.2 k) (0, σ) u (δ σ)).b t i)
      ((trueData κ χ εg w g u).writeMove M.S εg u m.2 k t i) 0 := by
  have h1 := ((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hasDerivAt_stepVal_dl (g k).2.1
    (m.2 k).2.1.1 (m.2 k).2.1.2.1 (m.2 k).2.1.2.2 hn (εg k) u hδ t i)).const_mul 2
  rw [stepVal_zero_dl _ _ _ _ hn, zero_mul, add_zero, hδ0] at h1
  refine h1.congr_deriv ?_
  have h2 : (trueData κ χ εg w g u).b k t i
      = 2 * Real.sigmoid ((Skips.rmsNorm (εg k) u * (g k).2.1) t i) := rfl
  rw [FirstOrder.writeMove, h2]
  ring

omit [Fintype T] in
include hn hδ0 hδ in
/-- **The derivative of the mixing matrix in `σ`,** at `τ = 0`: `Ȧ_k`. -/
private theorem hasDerivAt_A_dl (t : T) (i r : Fin n) :
    HasDerivAt (fun σ => (stepConn_dl M.S (εg k) (g k) (m.2 k) (0, σ) u (δ σ)).A t i r)
      ((trueData κ χ εg w g u).mixMove M.S εg u m.2 k t i r) 0 := by
  have h1 : HasDerivAt (fun σ => Matrix.of fun r r' => stepVal_dl (εg k) (g k).2.2 (m.2 k).2.2.1
      (fun e => (m.2 k).2.2.2.1 e.1 e.2) (m.2 k).2.2.2.2 (0, σ) u (δ σ) t (r, r'))
      (Matrix.of fun r r' => FirstOrder.gateDir (εg k) u (δ 0) (m.2 k).2.2.1
        (fun e => (m.2 k).2.2.2.1 e.1 e.2) t (r, r')) 0 :=
    hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun r' =>
      hasDerivAt_stepVal_dl (g k).2.2 (m.2 k).2.2.1 (fun e => (m.2 k).2.2.2.1 e.1 e.2) _ hn (εg k)
        u hδ t (r, r')
  have h2 := (M.analytic _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) h1 (y := (trueData κ χ εg w g u).Ω k t)
      (Matrix.ext fun r r' => by
        rw [of_apply, stepVal_zero_dl _ _ _ _ hn, zero_mul, add_zero]
        rfl)
  rw [hδ0] at h2
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 i) r

omit [Fintype T] in
include hn in
/-- The connections at `τ = 0` and `σ = 0`: `a_k`, `A_k`, `b_k`. -/
private theorem stepConn_zero_dl (Δ : Fin n → Matrix T d ℝ) :
    stepConn_dl M.S (εg k) (g k) (m.2 k) (0, 0) u Δ = (trueData κ χ εg w g u).connWith M.S k := by
  simp only [stepConn_dl, stepVal_zero_dl _ _ _ _ hn, zero_mul, add_zero]
  rfl

omit [Fintype T] [Fintype d] in
/-- Equal streams `u` are read as `ā u`. -/
private theorem read_equal_dl (c : Connections T n) (Δ : Fin n → Matrix T d ℝ) :
    c.read (fun i => u + (0 : ℝ) • Δ i) = scaleRows (fun t => ∑ i, c.a t i) u := by
  ext t j
  have h1 : (∑ i, c.a t i) * u t j = scaleRows (fun t => ∑ i, c.a t i) u t j := rfl
  simp only [← h1, Connections.read, of_apply, zero_smul, add_zero, Finset.sum_mul]

include hκ hχ hn hδ0 hδ in
/-- **The derivative of the output of a layer in `σ`,** at `τ = 0`: `ȯ_k`. -/
private theorem hasDerivAt_out_dl (t : T) (j : d) :
    HasDerivAt (fun σ => (κ k).out (w k + σ • m.1 k) ((χ k.castSucc).map
        ((stepConn_dl M.S (εg k) (g k) (m.2 k) (0, σ) u (δ σ)).read
          fun i => u + (0 : ℝ) • δ σ i)) t j)
      ((trueData κ χ εg w g u).outMove M.S χ εg u m k t j) 0 := by
  simp only [read_equal_dl]
  -- what the layer reads
  have hr : HasDerivAt (fun σ => scaleRows (fun t =>
      ∑ i, (stepConn_dl M.S (εg k) (g k) (m.2 k) (0, σ) u (δ σ)).a t i) u)
      (scaleRows (fun t => ∑ i, (trueData κ χ εg w g u).readMove M.S εg u m.2 k t i) u) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        hasDerivAt_a_dl M hn w g m u k hδ0 hδ t i).mul_const (u t j)
  have hr0 : scaleRows (fun t =>
      ∑ i, (stepConn_dl M.S (εg k) (g k) (m.2 k) (0, 0) u (δ 0)).a t i) u
      = scaleRows (fun t => ∑ i, (trueData κ χ εg w g u).a k t i) u := by
    rw [stepConn_zero_dl (κ := κ) (χ := χ) (εg := εg) M hn w g m u k]
    rfl
  -- the normalization of the layer and the layer
  have hv := ((analytic_map_mhl (hχ k.castSucc)) _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hr hr0.symm
  have hq : HasDerivAt (fun σ : ℝ => w k + σ • m.1 k) (m.1 k) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (m.1 k)).const_add (w k)
    rwa [one_smul] at h1
  have ho := hasDerivAt_two_mhl (Φ := (κ k).out) (a₀ := w k)
    (b₀ := layerInput (χ k.castSucc) (readGate (εg k) (g k) u) u)
    ((hκ k) _ (Set.mem_univ _)).differentiableAt hq hv
    (by simp only [zero_smul, add_zero]) (congrArg (χ k.castSucc).map hr0)
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 ho t) j

end Layer

include hκ hχ hn in
/-- **The rescaled states at `τ = 0`** are `Δ_ℓ`, and their derivative in `σ` is `Γ_ℓ`. -/
private theorem stepState_zero_dl (ℓ : Fin (L + 1)) :
    stepState_dl M.S κ χ εg x E Ed w g m (0, 0) ℓ = (trueData κ χ εg w g (x * E)).state M.S ℓ
      ∧ ∀ i t j, HasDerivAt (fun σ => stepState_dl M.S κ χ εg x E Ed w g m (0, σ) ℓ i t j)
        ((trueData κ χ εg w g (x * E)).stateMove M.S χ εg (x * E) m ℓ i t j) 0 := by
  induction ℓ using Fin.induction with
  | zero =>
    have h0 : ∀ p, stepState_dl M.S κ χ εg x E Ed w g m p 0 = 0 := fun _ => rfl
    refine ⟨h0 _, fun i t j => ?_⟩
    simp only [h0, FirstOrder.stateMove_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hc := stepConn_zero_dl (κ := κ) (χ := χ) (εg := εg) M hn w g m (x * E) k
      (stepState_dl M.S κ χ εg x E Ed w g m (0, 0) k.castSucc)
    have hout0 : stepOut_dl M.S κ χ εg x E Ed w g m (0, 0) k
        (stepState_dl M.S κ χ εg x E Ed w g m (0, 0) k.castSucc)
        = (trueData κ χ εg w g (x * E)).o k := by
      simp only [stepOut_dl, stepIn_zero_dl]
      rw [read_equal_dl, hc, zero_smul, add_zero]
      rfl
    constructor
    · rw [stepState_succ_dl, FirstOrder.state_succ, stepIn_zero_dl, hc, hout0, ih0]
    · intro i t j
      have hd := fun i t j => (ih1 i t j).differentiableAt
      have hA := hasDerivAt_A_dl (κ := κ) (χ := χ) (εg := εg) M hn w g m (x * E) k ih0 hd t i
      have hb := hasDerivAt_b_dl (κ := κ) (χ := χ) (εg := εg) M hn w g m (x * E) k ih0 hd t i
      have ho := hasDerivAt_out_dl M hκ hχ hn w g m (x * E) k ih0 hd t j
      have h5 := (HasDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (hA r).fun_mul (ih1 r t j)).fun_add (hb.fun_mul ho)
      simp only [stepState_succ_dl, stepOut_dl, stepIn_zero_dl]
      refine h5.congr_deriv ?_
      have hout0' := congrFun (congrFun hout0 t) j
      simp only [stepOut_dl, stepIn_zero_dl] at hout0'
      have h6 := congrFun (congrFun (congrFun ((trueData κ χ εg w g (x * E)).stateMove_succ M.S χ εg
        (x * E) m k) i) t) j
      rw [hout0', hc, ih0, h6]
      simp only [FirstOrder.connWith, of_apply, Finset.sum_add_distrib]
      ring

end Rescaled

/-! ### The hidden states along the rescaled direction -/

/-- The derivative in `σ`, at `σ = 0`, of an analytic function of `(τ, σ)` converges as `τ → 0`. -/
private theorem tendsto_fderiv_snd_dl {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {c : ℝ}
    (hc : HasDerivAt (fun σ => f (0, σ)) c 0) :
    Tendsto (fun τ => fderiv ℝ f (τ, 0) (0, 1)) (𝓝[≠] 0) (𝓝 c) := by
  have h1 : ContDiff ℝ 1 f :=
    contDiff_iff_contDiffAt.2 fun p => (hf p (Set.mem_univ _)).contDiffAt
  have h2 : Continuous fun τ : ℝ => (((τ, 0), (0, 1)) : (ℝ × ℝ) × (ℝ × ℝ)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have h3 := (h1.continuous_fderiv_apply one_ne_zero).comp h2
  have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h5 : HasDerivAt (fun σ => f (0, σ)) (fderiv ℝ f (0, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => ((0 : ℝ), σ)) (0 : ℝ)
      (hf (0, 0) (Set.mem_univ _)).differentiableAt.hasFDerivAt
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  rw [hc.unique h5]
  exact h4

section Rescaled

/-- The derivative in `σ`, at `σ = 0`, of the rescaled hidden states. -/
private noncomputable def stepMove_dl (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (x : Matrix T dIn ℝ)
    (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (m : LayerWts κ × (Fin L → GateIn n d)) (τ : ℝ) (ℓ : Fin (L + 1)) (i : Fin n) :
    Matrix T d ℝ :=
  Matrix.of fun t j =>
    fderiv ℝ (fun p => stepState_dl S κ χ εg x E Ed w g m p ℓ i t j) (τ, 0) (0, 1)

variable (M : MixMap n) {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
  (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d))

include hκ hχ hεg in
/-- The rescaled hidden states along `σ`, at `σ = 0`. -/
private theorem hasDerivAt_stepState_dl (τ : ℝ) (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    HasDerivAt (fun σ => stepState_dl M.S κ χ εg x E Ed w g m (τ, σ) ℓ i t j)
      (stepMove_dl M.S κ χ εg x E Ed w g m τ ℓ i t j) 0 :=
  HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (τ, σ)) (0 : ℝ)
    (analytic_stepState_dl M hκ hχ hεg x E Ed w g m ℓ i t j (τ, 0)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt
    ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id (0 : ℝ)))

omit [Fintype T] in
/-- The hidden states of the network at the parameters `smallMhc`, for `τ ≠ 0`. -/
private theorem mhcHidden_small_dl {τ : ℝ} (hτ : τ ≠ 0) (ℓ : Fin (L + 1)) :
    mhcHidden M.S κ χ εg (smallMid_dl κ w g τ + (0 : ℝ) • stepMid_dl κ m τ)
        (x * (E + (0 : ℝ) • Ed)) ℓ
      = fun i => x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) ℓ i := by
  have h1 := mhcHidden_eq_dl M.S κ χ εg x E Ed w g m M.sum_row hτ 0 ℓ
  simp only [stepIn_dl, mul_zero, zero_smul, add_zero] at h1 ⊢
  exact h1

include hκ hχ hεg in
/-- **The derivative of the hidden states along the rescaled direction,** for `τ ≠ 0`:
`x Ė + ∂_σ δ_ℓ(τ, 0)`. -/
private theorem hasDerivAt_mhcHidden_dl {τ : ℝ} (hτ : τ ≠ 0) (ℓ : Fin (L + 1)) (i : Fin n) (t : T)
    (j : d) :
    HasDerivAt (fun s : ℝ => mhcHidden M.S κ χ εg (smallMid_dl κ w g τ + s • stepMid_dl κ m τ)
        (x * (E + s • Ed)) ℓ i t j)
      ((x * Ed) t j + stepMove_dl M.S κ χ εg x E Ed w g m τ ℓ i t j) 0 := by
  -- the states in the variables `τ` and `σ = s / τ`
  have h1 : ∀ s : ℝ, mhcHidden M.S κ χ εg (smallMid_dl κ w g τ + s • stepMid_dl κ m τ)
      (x * (E + s • Ed)) ℓ i t j = (x * E) t j + s * (x * Ed) t j
        + τ * stepState_dl M.S κ χ εg x E Ed w g m (τ, s * τ⁻¹) ℓ i t j := by
    intro s
    have hs : τ * (s * τ⁻¹) = s := by field_simp
    have h2 := congrFun (congrFun (congrFun
      (mhcHidden_eq_dl M.S κ χ εg x E Ed w g m M.sum_row hτ (s * τ⁻¹) ℓ) i) t) j
    simp only [stepIn_dl, hs] at h2
    refine h2.trans ?_
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [h1]
  have h3 : HasDerivAt (fun s : ℝ => s * τ⁻¹) τ⁻¹ 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const τ⁻¹
  have h4 : HasDerivAt (fun s : ℝ => s * (x * Ed) t j) ((x * Ed) t j) 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const ((x * Ed) t j)
  have h5 := HasDerivAt.comp_of_eq (0 : ℝ)
    (hasDerivAt_stepState_dl M hκ hχ hεg x E Ed w g m τ ℓ i t j) h3 (zero_mul _).symm
  refine ((h4.const_add _).fun_add (h5.const_mul τ)).congr_deriv ?_
  field_simp

include hκ hχ hεg hn in
/-- The rescaled hidden states converge to `Δ_ℓ` as `τ → 0`. -/
private theorem tendsto_stepState_dl (ℓ : Fin (L + 1)) :
    Tendsto (fun τ => stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) ℓ) (𝓝[≠] 0)
      (𝓝 ((trueData κ χ εg w g (x * E)).state M.S ℓ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
  have h2 : Continuous fun p => stepState_dl M.S κ χ εg x E Ed w g m p ℓ i t j :=
    continuousOn_univ.1 (analytic_stepState_dl M hκ hχ hεg x E Ed w g m ℓ i t j).continuousOn
  have h3 : Continuous fun τ : ℝ => stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) ℓ i t j :=
    h2.comp (continuous_id.prodMk continuous_const)
  have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [(stepState_zero_dl M hκ hχ hn x E Ed w g m ℓ).1] at h4
  exact h4

include hκ hχ hεg hn in
/-- The derivatives of the rescaled hidden states converge to `Γ_ℓ` as `τ → 0`. -/
private theorem tendsto_stepMove_dl (ℓ : Fin (L + 1)) :
    Tendsto (fun τ => stepMove_dl M.S κ χ εg x E Ed w g m τ ℓ) (𝓝[≠] 0)
      (𝓝 ((trueData κ χ εg w g (x * E)).stateMove M.S χ εg (x * E) m ℓ)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j =>
    tendsto_fderiv_snd_dl (analytic_stepState_dl M hκ hχ hεg x E Ed w g m ℓ i t j)
      ((stepState_zero_dl M hκ hχ hn x E Ed w g m ℓ).2 i t j)

include hκ hχ hεg hn in
/-- The hidden states converge to `u = x E` in every stream. -/
private theorem tendsto_streams_dl (ℓ : Fin (L + 1)) :
    Tendsto (fun τ : ℝ => fun i => x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) ℓ i)
      (𝓝[≠] 0) (𝓝 fun _ => x * E) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
  have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (tendsto_stepState_dl M hκ hχ hεg hn x E Ed w g m ℓ) i) t) j
  have h2 : Tendsto (fun τ : ℝ => τ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h3 := (h2.mul h1).const_add ((x * E) t j)
  rw [zero_mul, add_zero] at h3
  exact h3

include hκ hχ hεg hn in
/-- The derivatives of the hidden states converge to `x Ė + Γ_ℓ`. -/
private theorem tendsto_moves_dl (ℓ : Fin (L + 1)) :
    Tendsto (fun τ : ℝ => fun i => x * Ed + stepMove_dl M.S κ χ εg x E Ed w g m τ ℓ i)
      (𝓝[≠] 0) (𝓝 fun i =>
        x * Ed + (trueData κ χ εg w g (x * E)).stateMove M.S χ εg (x * E) m ℓ i) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
  have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
    (tendsto_stepMove_dl M hκ hχ hεg hn x E Ed w g m ℓ) i) t) j
  exact h1.const_add ((x * Ed) t j)

end Rescaled

/-! ### The readout -/

/-- **The derivative of the readout.** If the output is `χ(S(s)) (D + s Ḋ)` along the line
`θ + s v` of the parameters, its derivative along `v` is `Dχ(S(0))[S'] D + χ(S(0)) Ḋ`. -/
private theorem fderiv_readout_dl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → Matrix T dOut ℝ} (hF : AnalyticOnNhd ℝ F Set.univ) {χ : Normalization} (hχ : χ.Pos)
    {θ v : V} {S : ℝ → Matrix T d ℝ} {S₀ S' : Matrix T d ℝ} {D Dd : Matrix d dOut ℝ}
    (hFS : ∀ s : ℝ, F (θ + s • v) = χ.map (S s) * (D + s • Dd)) (h0 : S 0 = S₀)
    (hS : ∀ t j, HasDerivAt (fun s => S s t j) (S' t j) 0) :
    fderiv ℝ F θ v
      = fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) S₀ S' * D + χ.map S₀ * Dd := by
  have hs : HasDerivAt (fun s : ℝ => θ + s • v) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    rwa [one_smul] at h1
  have h2 := (hF θ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hs
    (by rw [zero_smul, add_zero])
  have hS1 : HasDerivAt S S' 0 := hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => hS t j
  have h3 := (analytic_map_mhl hχ _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hS1 h0.symm
  -- compare the two derivatives, entry by entry
  ext t o
  have hD : ∀ k, HasDerivAt (fun s : ℝ => (D + s • Dd) k o) (Dd k o) 0 := fun k => by
    have h4 := ((hasDerivAt_id (0 : ℝ)).mul_const (Dd k o)).const_add (D k o)
    rwa [one_mul] at h4
  have h5 := hasDerivAt_mul_apply_mhl (fun k => hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) k) hD
  have h6 : HasDerivAt (fun s : ℝ => F (θ + s • v) t o) (fderiv ℝ F θ v t o) 0 :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) o
  simp only [hFS] at h6
  refine (h6.unique h5).trans ?_
  simp only [Function.comp_apply, zero_smul, add_zero, h0, Matrix.add_apply]
  rfl

/-! ### The gates at the end -/

/-- **The change of the combination `a h` of the streams at the end,** where the streams are `h` and
move by `v`, and the parameters of the gates `a = σ(ĥ (φ̄ / n, …, φ̄ / n))` move by `φ̄̇`, `β̇` and
`τ⁻¹ ψ`. At the streams `h = 𝟏 u + τ δ` the block differences act through
`τ⁻¹ ĥ ψ = ς(h)^{-1/2} vec(δ) ψ`. -/
private noncomputable def endSumDir_dl (ε : ℝ) (φ φd : Matrix d (Fin n) ℝ)
    (ψ : Matrix (Fin n × d) (Fin n) ℝ) (β : Fin n → ℝ) (h v δ : Fin n → Matrix T d ℝ) :
    Matrix T d ℝ :=
  Matrix.of fun t j => ∑ i, (Real.sigmoid ((gateState ε h * blockConst n φ) t i)
      * (1 - Real.sigmoid ((gateState ε h * blockConst n φ) t i))
      * ((fderiv ℝ (Skips.rmsNorm ε) (stackRows h) (stackRows v) * blockConst n φ) t i
        + ((gateState ε h * blockConst n φd) t i
          + rmsFactor ε (stackRows h) t * (stackRows δ * ψ) t i) + β i) * h i t j
    + Real.sigmoid ((gateState ε h * blockConst n φ) t i) * v i t j)

/-- The change of the combination at the end is continuous in the streams, their changes and `δ`
together. -/
private theorem continuous_endSumDir_dl {ε : ℝ} (hε : 0 < ε) (φ φd : Matrix d (Fin n) ℝ)
    (ψ : Matrix (Fin n × d) (Fin n) ℝ) (β : Fin n → ℝ) :
    Continuous fun q : (Fin n → Matrix T d ℝ) × (Fin n → Matrix T d ℝ) × (Fin n → Matrix T d ℝ) =>
      endSumDir_dl ε φ φd ψ β q.1 q.2.1 q.2.2 := by
  have hent : ∀ i t j, Continuous fun h : Fin n → Matrix T d ℝ => h i t j := fun i t j =>
    (continuous_apply j).comp ((continuous_apply t).comp (continuous_apply i))
  have hst : Continuous fun h : Fin n → Matrix T d ℝ => stackRows h :=
    continuous_pi fun t => continuous_pi fun q => hent q.1 t q.2
  have hN : ContDiff ℝ 1 (Skips.rmsNorm ε : Matrix T (Fin n × d) ℝ → Matrix T (Fin n × d) ℝ) :=
    contDiff_iff_contDiffAt.2 fun h =>
      (Skips.analyticOnNhd_rmsNorm hε h (Set.mem_univ _)).contDiffAt
  have hg : ∀ (φ : Matrix d (Fin n) ℝ) t i, Continuous fun h : Fin n → Matrix T d ℝ =>
      (gateState ε h * blockConst n φ) t i := fun φ t i =>
    ((hN.continuous.comp hst).matrix_mul continuous_const).matrix_elem t i
  have hD : ∀ t i, Continuous fun q : (Fin n → Matrix T d ℝ) × (Fin n → Matrix T d ℝ) =>
      (fderiv ℝ (Skips.rmsNorm ε) (stackRows q.1) (stackRows q.2) * blockConst n φ) t i :=
    fun t i => (((hN.continuous_fderiv_apply one_ne_zero).comp ((hst.comp continuous_fst).prodMk
      (hst.comp continuous_snd))).matrix_mul continuous_const).matrix_elem t i
  have ha : ∀ i t j, AnalyticOnNhd ℝ (fun h : Fin n → Matrix T d ℝ => h i t j) Set.univ :=
    fun i t j => analytic_entry_mhl (f := fun h : Fin n → Matrix T d ℝ => h i)
      (analyticOnNhd_pi_iff.1 analyticOnNhd_id i) t j
  have hr : ∀ t, Continuous fun h : Fin n → Matrix T d ℝ => rmsFactor ε (stackRows h) t := fun t =>
    continuousOn_univ.1
      (analytic_rmsFactor_mhl hε (u := stackRows) fun q => ha q.1 t q.2).continuousOn
  have hψ : ∀ t i, Continuous fun h : Fin n → Matrix T d ℝ => (stackRows h * ψ) t i := fun t i =>
    (hst.matrix_mul continuous_const).matrix_elem t i
  refine continuous_pi fun t => continuous_pi fun j => ?_
  simp only [endSumDir_dl, of_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 := continuous_fst (X := Fin n → Matrix T d ℝ)
    (Y := (Fin n → Matrix T d ℝ) × (Fin n → Matrix T d ℝ))
  have h2 := (continuous_snd (X := Fin n → Matrix T d ℝ)
    (Y := (Fin n → Matrix T d ℝ) × (Fin n → Matrix T d ℝ)))
  have h3 := continuous_fst.comp h2
  have h4 := continuous_snd.comp h2
  have hc := _root_.continuous_sigmoid.comp ((hg φ t i).comp h1)
  exact (((hc.mul (continuous_const.sub hc)).mul ((((hD t i).comp (h1.prodMk h3)).add
    (((hg φd t i).comp h1).add (((hr t).comp h1).mul ((hψ t i).comp h4)))).add
      continuous_const)).mul ((hent i t j).comp h1)).add (hc.mul ((hent i t j).comp h3))

/-- **Along any changes of equal streams, `ĥ` acts through equal blocks as the mean of the changes
acts on one stream:** `DN(𝟏 u)[v] (φ̄ / n, …, φ̄ / n) = DN(u)[(1/n) ∑_i v_i] φ̄`. -/
private theorem stateDir_mul_blockConst_dl {c : Type} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (u : Matrix T d ℝ) (v : Fin n → Matrix T d ℝ) (φ : Matrix d c ℝ) (t : T) (e : c) :
    (stateDir ε u v * blockConst n φ) t e
      = (fderiv ℝ (Skips.rmsNorm ε) u ((n : ℝ)⁻¹ • ∑ i, v i) * φ) t e := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hU : ∀ l, ((n : ℝ)⁻¹ • ∑ i, v i) t l = (n : ℝ)⁻¹ * ∑ i, v i t l := fun l => by
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  -- the derivative of RMSNorm at one stream
  have h1 : ∀ j, fderiv ℝ (Skips.rmsNorm ε) u ((n : ℝ)⁻¹ • ∑ i, v i) t j
      = rmsFactor ε u t * ((n : ℝ)⁻¹ * ∑ i, v i t j)
        - ((n : ℝ)⁻¹ * (∑ l, u t l * ∑ i, v i t l) / (Fintype.card d : ℝ) * rmsFactor ε u t ^ 3)
          * u t j := by
    intro j
    have h2 : u t ⬝ᵥ ((n : ℝ)⁻¹ • ∑ i, v i) t = (n : ℝ)⁻¹ * ∑ l, u t l * ∑ i, v i t l := by
      simp only [dotProduct, hU, Finset.mul_sum, mul_left_comm]
    rw [← hU, ← h2]
    exact congrFun (congrFun (Skips.fderiv_rmsNorm_apply hε u ((n : ℝ)⁻¹ • ∑ i, v i)) t) j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
  simp only [stateDir_apply_mhl hn hε, blockConst, of_apply, h1, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The change of the combination at the end when all streams are `u`** and move by `p + Γ_i`: the
terms of `gateEndExpr` and of `endMove`. -/
private theorem endSumDir_equal_dl (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (φ φd : Matrix d (Fin n) ℝ)
    (ψ : Matrix (Fin n × d) (Fin n) ℝ) (β : Fin n → ℝ) (u p : Matrix T d ℝ)
    (Γ Δ : Fin n → Matrix T d ℝ) :
    endSumDir_dl ε φ φd ψ β (fun _ => u) (fun i => p + Γ i) Δ
      = Matrix.of fun t j => (∑ i, endRow ε φ u t i) * p t j
        + (∑ i, endRow ε φ u t i * (1 - endRow ε φ u t i) * ((Skips.rmsNorm ε u * φd) t i + β i
            + (fderiv ℝ (Skips.rmsNorm ε) u p * φ) t i)) * u t j
        + (∑ i, endRow ε φ u t i * Γ i t j
          + (∑ i, endRow ε φ u t i * (1 - endRow ε φ u t i) * (rmsFactor ε u t
            * (stackRows Δ * ψ) t i
              + (fderiv ℝ (Skips.rmsNorm ε) u ((n : ℝ)⁻¹ • ∑ i, Γ i) * φ) t i)) * u t j) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the mean of the changes
  have hm : (n : ℝ)⁻¹ • ∑ i, (p + Γ i) = p + (n : ℝ)⁻¹ • ∑ i, Γ i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have h1 : ∀ t i, (fderiv ℝ (Skips.rmsNorm ε) (stackRows fun _ : Fin n => u)
      (stackRows fun i => p + Γ i) * blockConst n φ) t i
      = (fderiv ℝ (Skips.rmsNorm ε) u p * φ) t i
        + (fderiv ℝ (Skips.rmsNorm ε) u ((n : ℝ)⁻¹ • ∑ i, Γ i) * φ) t i := fun t i => by
    refine (stateDir_mul_blockConst_dl hn hε u (fun i => p + Γ i) φ t i).trans ?_
    rw [hm, map_add, Matrix.add_mul, Matrix.add_apply]
  ext t j
  simp only [endSumDir_dl, h1, gateState_mul_blockConst_mhl hn, rmsFactor_stackRows_mhl hn,
    of_apply, Matrix.add_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [endRow]
  ring

/-- **The derivative of the gates at the end** along a line of their parameters and a curve of the
streams. -/
private theorem hasDerivAt_endGate_dl {ε : ℝ} (hε : 0 < ε) {h : ℝ → Fin n → Matrix T d ℝ}
    {h₀ v : Fin n → Matrix T d ℝ} (h00 : h 0 = h₀)
    (hh : ∀ i t j, HasDerivAt (fun s => h s i t j) (v i t j) 0)
    (φ φ' : Matrix (Fin n × d) (Fin n) ℝ) (β : Fin n → ℝ) (t : T) (i : Fin n) :
    HasDerivAt (fun s : ℝ => endGate ε ((φ, 0, 1) + s • (φ', β, 0) : EndIn n d) (h s) t i)
      (Real.sigmoid ((gateState ε h₀ * φ) t i) * (1 - Real.sigmoid ((gateState ε h₀ * φ) t i))
        * ((fderiv ℝ (Skips.rmsNorm ε) (stackRows h₀) (stackRows v) * φ) t i
          + (gateState ε h₀ * φ') t i + β i)) 0 := by
  classical
  have key : ∀ s : ℝ, endGate ε ((φ, 0, 1) + s • (φ', β, 0) : EndIn n d) (h s) t i
      = Real.sigmoid ((gateState ε (h s) * (φ + s • φ')) t i + s * β i) := by
    intro s
    show Real.sigmoid ((1 + s * 0) * (gateState ε (h s) * (φ + s • φ')) t i + (0 + s * β i)) = _
    rw [mul_zero, add_zero, one_mul, zero_add]
  simp only [key]
  -- the state `ĥ` along the curve
  have h1 : HasDerivAt (fun s => stackRows (h s)) (stackRows v) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun q => hh q.1 t q.2
  have h2 : HasDerivAt (fun s => gateState ε (h s))
      (fderiv ℝ (Skips.rmsNorm ε) (stackRows h₀) (stackRows v)) 0 :=
    (Skips.differentiable_rmsNorm hε _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [h00])
  have h3 : ∀ q, HasDerivAt (fun s => gateState ε (h s) t q)
      (fderiv ℝ (Skips.rmsNorm ε) (stackRows h₀) (stackRows v) t q) 0 := fun q =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) q
  have hs : ∀ a : ℝ, HasDerivAt (fun s : ℝ => s * a) a 0 := fun a => by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const a
  have h4 : ∀ q, HasDerivAt (fun s : ℝ => (φ + s • φ') q i) (φ' q i) 0 := fun q =>
    (hs _).const_add _
  have h5 := (hasDerivAt_mul_apply_mhl h3 h4).fun_add (hs (β i))
  have h6 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ) h5
  simp only [zero_smul, add_zero, zero_mul, h00] at h6
  exact h6

/-- **The derivative of the combination `a h` at the end** along the rescaled direction, when the
streams are `u + τ δ_i` and move by `v`. -/
private theorem hasDerivAt_combine_dl {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : τ ≠ 0) (u : Matrix T d ℝ)
    (δ : Fin n → Matrix T d ℝ) {h : ℝ → Fin n → Matrix T d ℝ} {v : Fin n → Matrix T d ℝ}
    (h00 : h 0 = fun i => u + τ • δ i)
    (hh : ∀ i t j, HasDerivAt (fun s => h s i t j) (v i t j) 0) (φ φd : Matrix d (Fin n) ℝ)
    (ψ : Matrix (Fin n × d) (Fin n) ℝ) (hψ : blockSum ψ = 0) (β : Fin n → ℝ) (t : T) (j : d) :
    HasDerivAt (fun s : ℝ => combine (endGate ε ((blockConst n φ, 0, 1)
        + s • (blockConst n φd + τ⁻¹ • ψ, β, 0) : EndIn n d) (h s)) (h s) t j)
      (endSumDir_dl ε φ φd ψ β (fun i => u + τ • δ i) v δ t j) 0 := by
  -- the block differences see only `τ δ`
  have hψ' : blockDiff ψ = ψ := by
    ext q e
    rw [blockDiff, hψ, Matrix.sub_apply]
    show ψ q e - 0 / (n : ℝ) = ψ q e
    rw [zero_div, sub_zero]
  have h1 : ∀ i, (gateState ε (fun i => u + τ • δ i) * (blockConst n φd + τ⁻¹ • ψ)) t i
      = (gateState ε (fun i => u + τ • δ i) * blockConst n φd) t i
        + rmsFactor ε (stackRows fun i => u + τ • δ i) t * (stackRows δ * ψ) t i := by
    intro i
    have h2 := stackRows_mul_blockDiff_mhl u τ δ ψ t i
    rw [hψ'] at h2
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      gateState_mul_mhl ε _ ψ, h2, smul_eq_mul]
    field_simp
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_endGate_dl hε h00 hh (blockConst n φ) (blockConst n φd + τ⁻¹ • ψ) β t i).fun_mul
      (hh i t j)
  refine h3.congr_deriv ?_
  simp only [endSumDir_dl, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : endGate ε ((blockConst n φ, 0, 1)
      + (0 : ℝ) • (blockConst n φd + τ⁻¹ • ψ, β, 0) : EndIn n d) (h 0) t i
      = Real.sigmoid ((gateState ε (fun i => u + τ • δ i) * blockConst n φ) t i) := by
    rw [zero_smul, add_zero, h00]
    show Real.sigmoid (1 * _ + 0) = _
    rw [one_mul, add_zero]
  rw [h4, h1, h00]

/-- The combination of the streams at the end, at gates with `n` equal blocks, is continuous in the
streams. -/
private theorem continuous_combine_dl {ε : ℝ} (hε : 0 < ε) (φ : Matrix d (Fin n) ℝ) :
    Continuous fun h : Fin n → Matrix T d ℝ =>
      combine (endGate ε (blockConst n φ, 0, 1) h) h := by
  classical
  have hent : ∀ i t j, Continuous fun h : Fin n → Matrix T d ℝ => h i t j := fun i t j =>
    (continuous_apply j).comp ((continuous_apply t).comp (continuous_apply i))
  have hst : Continuous fun h : Fin n → Matrix T d ℝ => stackRows h :=
    continuous_pi fun t => continuous_pi fun q => hent q.1 t q.2
  have hN : Continuous (Skips.rmsNorm ε : Matrix T (Fin n × d) ℝ → Matrix T (Fin n × d) ℝ) :=
    (Skips.differentiable_rmsNorm hε).continuous
  have hg : ∀ t i, Continuous fun h : Fin n → Matrix T d ℝ =>
      (gateState ε h * blockConst n φ) t i := fun t i =>
    ((hN.comp hst).matrix_mul continuous_const).matrix_elem t i
  refine continuous_pi fun t => continuous_pi fun j => ?_
  show Continuous fun h : Fin n → Matrix T d ℝ =>
    ∑ i, Real.sigmoid (1 * (gateState ε h * blockConst n φ) t i + 0) * h i t j
  refine continuous_finsetSum _ fun i _ => ?_
  exact (_root_.continuous_sigmoid.comp ((continuous_const.mul (hg t i)).add
    continuous_const)).mul (hent i t j)

omit [Fintype T] in
/-- The combination of equal streams `u` at the end is `c̄ u`. -/
private theorem combine_equal_dl (hn : 1 ≤ n) (ε : ℝ) (φ : Matrix d (Fin n) ℝ)
    (u : Matrix T d ℝ) :
    combine (endGate ε (blockConst n φ, 0, 1) fun _ : Fin n => u) (fun _ => u)
      = scaleRows (fun t => ∑ i, endRow ε φ u t i) u := by
  ext t j
  have h1 : (∑ i, endRow ε φ u t i) * u t j = scaleRows (fun t => ∑ i, endRow ε φ u t i) u t j :=
    rfl
  rw [← h1, Finset.sum_mul]
  show ∑ i, Real.sigmoid (1 * (gateState ε (fun _ : Fin n => u) * blockConst n φ) t i + 0) * u t j
    = ∑ i, endRow ε φ u t i * u t j
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, add_zero, gateState_mul_blockConst_mhl hn]
  rfl

/-! ### The derivative of the output for `τ ≠ 0` -/

section Rescaled

variable (M : MixMap n) {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
  (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d)) (D Dd : Matrix d dOut ℝ)

include hκ hχ hεg in
/-- **The derivative of the output for `τ ≠ 0`,** along the rescaled direction, with the sum of the
streams at the end. -/
private theorem fderiv_mhcFamWith_dl {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (fun θ => mhcFamWith M.S κ χ εg θ x) (smallMhc κ E w g D τ)
        (stepDir κ n τ (Ed, m, Dd))
      = fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ)
          (∑ i, (x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i))
          (∑ i, (x * Ed + stepMove_dl M.S κ χ εg x E Ed w g m τ (Fin.last L) i)) * D
        + (χ (Fin.last L)).map
          (∑ i, (x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)) * Dd := by
  -- the output along the line
  have h1 : ∀ s : ℝ, mhcFamWith M.S κ χ εg
      (smallMhc κ E w g D τ + s • stepDir κ n τ (Ed, m, Dd)) x
      = (χ (Fin.last L)).map (∑ i, mhcHidden M.S κ χ εg
        (smallMid_dl κ w g τ + s • stepMid_dl κ m τ) (x * (E + s • Ed)) (Fin.last L) i)
        * (D + s • Dd) := fun s => rfl
  refine fderiv_readout_dl (analyticOnNhd_mhcFamWith M κ hκ hχ hεg x) (hχ (Fin.last L)) h1 ?_
    fun t j => ?_
  · simp only [mhcHidden_small_dl M x E Ed w g m hτ]
  · simp only [Matrix.sum_apply]
    exact HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_mhcHidden_dl M hκ hχ hεg x E Ed w g m hτ (Fin.last L) i t j

end Rescaled

section Rescaled

variable (M : MixMap n) {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
  (x : Matrix T dIn ℝ) (E Ed : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
  (m : LayerWts κ × (Fin L → GateIn n d)) (D Dd : Matrix d dOut ℝ)

include hκ hχ hεg in
/-- **The derivative of the output for `τ ≠ 0`,** along the rescaled direction, with a learned
end. -/
private theorem fderiv_mhcEndFam_dl {εe : ℝ} (hεe : 0 < εe) (φ φd : Matrix d (Fin n) ℝ)
    (ψ : blockDiffs n d (Fin n)) (β : Fin n → ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (fun θ => mhcEndFam M.S κ χ εg εe θ x) (smallEnd κ E w g φ D τ)
        (stepEndDir κ n τ (Ed, (m, φd, ψ, β), Dd))
      = fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ)
          (combine (endGate εe (blockConst n φ, 0, 1) fun i => x * E
              + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)
            fun i => x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)
          (endSumDir_dl εe φ φd (ψ : Matrix (Fin n × d) (Fin n) ℝ) β
            (fun i => x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)
            (fun i => x * Ed + stepMove_dl M.S κ χ εg x E Ed w g m τ (Fin.last L) i)
            (stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L))) * D
        + (χ (Fin.last L)).map
          (combine (endGate εe (blockConst n φ, 0, 1) fun i => x * E
              + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)
            fun i => x * E + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)
          * Dd := by
  -- the output along the line
  have h1 : ∀ s : ℝ, mhcEndFam M.S κ χ εg εe
      (smallEnd κ E w g φ D τ + s • stepEndDir κ n τ (Ed, (m, φd, ψ, β), Dd)) x
      = (χ (Fin.last L)).map (combine (endGate εe ((blockConst n φ, 0, 1)
          + s • (blockConst n φd + τ⁻¹ • (ψ : Matrix (Fin n × d) (Fin n) ℝ), β, 0) : EndIn n d)
          (mhcHidden M.S κ χ εg (smallMid_dl κ w g τ + s • stepMid_dl κ m τ) (x * (E + s • Ed))
            (Fin.last L)))
          (mhcHidden M.S κ χ εg (smallMid_dl κ w g τ + s • stepMid_dl κ m τ) (x * (E + s • Ed))
            (Fin.last L))) * (D + s • Dd) := fun s => rfl
  have h2 := mhcHidden_small_dl (χ := χ) (εg := εg) M x E Ed w g m hτ (Fin.last L)
  refine fderiv_readout_dl (analyticOnNhd_mhcEndFam M κ hκ hχ hεg hεe x) (hχ (Fin.last L)) h1 ?_
    fun t j => ?_
  · simp only [h2]
    rw [zero_smul, add_zero]
  · exact hasDerivAt_combine_dl hεe hτ (x * E) _ h2
      (hasDerivAt_mhcHidden_dl M hκ hχ hεg x E Ed w g m hτ (Fin.last L)) φ φd _ ψ.2 β t j

end Rescaled

/-! ### The limits -/

/-- **Small writes, with the sum of the streams at the end:** as `τ → 0`, the derivative of the
output at `smallMhc` along the rescaled direction converges to the expression of Lemma 7 with
`m = n` and `Ψ = 𝟏^⊤ Γ_L`. -/
theorem tendsto_fderiv_mhcFamWith (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ)
    (η : Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d)) × Matrix d dOut ℝ) :
    Tendsto (fun τ => fderiv ℝ (fun θ => mhcFamWith M.S κ χ εg θ x) (smallMhc κ E w g D τ)
        (stepDir κ n τ η)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
          ((n : ℝ) • (x * η.1)
            + (trueData κ χ εg w g (x * E)).sumMove M.S χ εg (x * E) η.2.1) * D
        + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * η.2.2)) := by
  obtain ⟨Ed, m, Dd⟩ := η
  -- the sum of the streams converges to `n u`
  have h1 : Tendsto (fun τ : ℝ => ∑ i, (x * E
      + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i)) (𝓝[≠] 0)
      (𝓝 ((n : ℝ) • (x * E))) := by
    have h2 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_pi_nhds.1 (tendsto_streams_dl M hκ hχ hεg hn x E Ed w g m (Fin.last L)) i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h2
    exact h2
  -- and its derivative to `n x Ė + 𝟏^⊤ Γ_L`
  have h3 : Tendsto (fun τ : ℝ => ∑ i, (x * Ed
      + stepMove_dl M.S κ χ εg x E Ed w g m τ (Fin.last L) i)) (𝓝[≠] 0)
      (𝓝 ((n : ℝ) • (x * Ed) + (trueData κ χ εg w g (x * E)).sumMove M.S χ εg (x * E) m)) := by
    have h2 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_pi_nhds.1 (tendsto_moves_dl M hκ hχ hεg hn x E Ed w g m (Fin.last L)) i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← FirstOrder.sumMove_apply] at h2
    exact h2
  have h4 := ((continuous_readout_mhl (hχ (Fin.last L)) D Dd).tendsto _).comp (h1.prodMk_nhds h3)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (fderiv_mhcFamWith_dl M hκ hχ hεg x E Ed w g m D Dd hτ).symm

/-- **Small writes, with gates at the end:** as `τ → 0`, the derivative of the output at `smallEnd`
along the rescaled direction converges to `gateEndExpr`, with the part `Λ = endMove` of the layers
and of the block differences at the end. -/
theorem tendsto_fderiv_mhcEndFam (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) {εe : ℝ} (hεe : 0 < εe)
    (hn : 1 ≤ n) (E : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (φ : Matrix d (Fin n) ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ)
    (η : EndDirs κ n dIn dOut) :
    Tendsto (fun τ => fderiv ℝ (fun θ => mhcEndFam M.S κ χ εg εe θ x) (smallEnd κ E w g φ D τ)
        (stepEndDir κ n τ η)) (𝓝[≠] 0)
      (𝓝 (gateEndExpr (χ (Fin.last L)) εe φ D (x * E) (x * η.1)
        ((trueData κ χ εg w g (x * E)).endMove M.S χ εg εe φ (endRow εe φ (x * E)) (x * E)
          (η.2.1.1, (η.2.1.2.2.1 : Matrix (Fin n × d) (Fin n) ℝ)))
        η.2.1.2.1 η.2.1.2.2.2 η.2.2)) := by
  obtain ⟨Ed, ⟨m, φd, ψ, β⟩, Dd⟩ := η
  have hs := tendsto_streams_dl M hκ hχ hεg hn x E Ed w g m (Fin.last L)
  have hv := tendsto_moves_dl M hκ hχ hεg hn x E Ed w g m (Fin.last L)
  have hδ := tendsto_stepState_dl M hκ hχ hεg hn x E Ed w g m (Fin.last L)
  -- the combination of the streams converges to `c̄ u`
  have h1 : Tendsto (fun τ : ℝ => combine (endGate εe (blockConst n φ, 0, 1) fun i => x * E
      + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i) fun i => x * E
      + τ • stepState_dl M.S κ χ εg x E Ed w g m (τ, 0) (Fin.last L) i) (𝓝[≠] 0)
      (𝓝 (scaleRows (fun t => ∑ i, endRow εe φ (x * E) t i) (x * E))) := by
    have h2 := ((continuous_combine_dl hεe φ).tendsto _).comp hs
    rw [combine_equal_dl hn] at h2
    exact h2
  -- and its derivative to the argument of `gateEndExpr`
  have h3 := ((continuous_endSumDir_dl (T := T) hεe φ φd (ψ : Matrix (Fin n × d) (Fin n) ℝ)
    β).tendsto _).comp (hs.prodMk_nhds (hv.prodMk_nhds hδ))
  dsimp only at h3
  rw [endSumDir_equal_dl hn hεe, ← FirstOrder.sumMove_apply] at h3
  have h4 := ((continuous_readout_mhl (hχ (Fin.last L)) D Dd).tendsto _).comp (h1.prodMk_nhds h3)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (fderiv_mhcEndFam_dl M hκ hχ hεg x E Ed w g m D Dd hεe φ φd ψ β hτ).symm

end HyperLatent
