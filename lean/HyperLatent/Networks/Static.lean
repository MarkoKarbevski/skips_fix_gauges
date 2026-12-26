import HyperLatent.Networks.Residual
import HyperLatent.Networks.StaticFlat
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# The functional dimension with static hyper-connections (Theorem 4, for abstract layers)

Paper, **Theorem 4** (Functional dimension with static hyper-connections): "Let the layers be those
of Theorem 2. For almost all weights, static hyper-connections with `n` streams raise the functional
dimension of the residual network (1) with the same layers by

  `e(n, L) = (n - 1)(2L - 2n + 1)` if `2n ≤ L + 1`,  `L (L - 1)/2` if `2n ≥ L + 1`,

without normalization, and by `e(n, L) + L` under pre-RMSNorm. The same holds if the `A_ℓ` are
doubly stochastic matrices with positive entries, `a_ℓ ∈ (0, 1)^{1 × n}` and
`b_ℓ ∈ (0, 2)^{n × 1}`."

The proof (Appendix C.4): "A direction `(θ̇, 𝔭̇)` of the network with hyper-connections is flat if
and only if `(θ̇, DC(𝔭)[𝔭̇])` is flat for the dense network. […] So the flat directions have the
dimension `dim 𝔭 - dim 𝒞_n + dim 𝔤 + layer symmetries + ϱ`, and the functional dimension is
`(dim θ - dim 𝔤 - layer symmetries) + dim 𝒞_n - ϱ`. The bracket is the functional dimension of the
residual network (Theorem 2)."

As in `HyperLatent/Networks/Residual.lean`, the theorem is proved for any layers with symmetries
(`LayerSpec.HasSymmetries`) and a free form (`FreeForm`), and the values are given as
`functional dimension + dim 𝔤 + layer symmetries = dim θ + e(n, L)` (`+ L` under pre-RMSNorm), where
`dim θ` is the number of the parameters of the residual network. `staticGain n L` is `e(n, L)`.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dIn]
  [Fintype dOut] {n L : ℕ}

/-- What static hyper-connections add to the functional dimension of the residual network:
`e(n, L)` without normalization, `e(n, L) + L` under pre-RMSNorm. -/
def staticRise (χ : HiddenNorm L) (n : ℕ) : ℕ :=
  match χ with
  | .none => staticGain n L
  | .rms _ => staticGain n L + L

/-! ### The good point -/

/-- The family `C_kj = 1`, with the column of the embedding multiplied by `n`: the connections
`a_ℓ = 𝟏^⊤`, `A_ℓ = 1`, `b_ℓ = 𝟏/n`. -/
private def goodConn_sta (n L : ℕ) : ConnIdx L → ℝ := fun q => if q.1.2 = 0 then (n : ℝ) else 1

/-- The rows and columns of this family. -/
private theorem connFamilyEnds_good_sta (hn : 0 < n) :
    connFamilyEnds (((fun _ => 1), fun _ => (n : ℝ)⁻¹ • 1) :
      (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) = goodConn_sta n L := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∀ k : Fin (L + 1), readRows (fun _ : Fin L => (1 : Fin n → ℝ)) k = 1 := by
    intro k
    unfold readRows
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  funext q
  obtain ⟨⟨k, j⟩, hq⟩ := q
  show readRows (fun _ : Fin L => (1 : Fin n → ℝ)) k
    ⬝ᵥ writeCols (fun _ : Fin L => (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) j = if j = 0 then (n : ℝ) else 1
  rw [h1]
  clear hq
  revert j
  refine Fin.cases ?_ fun ℓ => ?_
  · rw [writeCols, Fin.cons_zero, one_dotProduct_one, Fintype.card_fin, ite_eq_left rfl]
  · rw [writeCols, Fin.cons_succ, dotProduct_smul, one_dotProduct_one, Fintype.card_fin,
      smul_eq_mul, inv_mul_cancel₀ hn', ite_eq_right (Fin.succ_ne_zero ℓ)]

/-- **The rescaling of the first column** by `r`, with `E` divided by `r`. -/
private noncomputable def scaleLin_sta (κ : Fin L → LayerSpec T d) (r : ℝ) :
    NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) where
  toFun θ := (r⁻¹ • θ.1, (θ.2.1.1, fun q => (if q.1.2 = 0 then r else 1) * θ.2.1.2 q), θ.2.2)
  map_add' θ θ' := by
    refine Prod.ext (smul_add _ _ _) (Prod.ext (Prod.ext rfl (funext fun q => ?_)) rfl)
    exact mul_add _ _ _
  map_smul' c θ := by
    refine Prod.ext (smul_comm _ _ _) (Prod.ext (Prod.ext rfl (funext fun q => ?_)) rfl)
    exact mul_left_comm _ _ _

omit [Fintype T] [DecidableEq T] in
/-- It preserves the function of the dense network. -/
private theorem denseFam_scale_sta (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) {r : ℝ}
    (hr : r ≠ 0) (θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (x : Matrix T dIn ℝ) :
    denseFam κ χ (scaleLin_sta κ r θ) x = denseFam κ χ θ x := by
  have h := denseEval_rescale_cols (lyr κ θ.2.1.1) χ.map (connExtend θ.2.1.2)
    (fun j => if j = 0 then r else 1) (fun j => by split_ifs; exacts [hr, one_ne_zero]) θ.1 θ.2.2 x
  unfold denseFam
  rw [← h]
  simp only [Fin.succ_ne_zero, ite_false, ite_true, inv_one, one_smul]
  refine denseEval_congr _ _ (fun k j hj => ?_) _ _ _
  show connExtend (fun q => (if q.1.2 = 0 then r else 1) * θ.2.1.2 q) k j
    = (if j = 0 then r else 1) * connExtend θ.2.1.2 k j
  simp only [connExtend, Matrix.of_apply, dite_eq_left hj]

/-- **Lemma 12 at this family:** by the rescaling, the dense network has there as few flat
directions as at `C = (1, …, 1)`. -/
private theorem exists_good_sta (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    (hn : 0 < n) :
    ∃ (E : Matrix dIn d ℝ) (w : LayerWts κ) (D : Matrix d dOut ℝ), Module.finrank ℝ
      (flatOf (denseFam κ χ) ((E, (w, goodConn_sta n L), D) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))))
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ + connRho χ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨θ₀, hθ₀⟩ := exists_finrank_flatOf_denseFam_le (dIn := dIn) (dOut := dOut) κ sym hχ hd hIn
    hOut hsym t hfree
  refine ⟨(n : ℝ)⁻¹ • θ₀.1, θ₀.2.1, θ₀.2.2, le_trans (le_of_eq ?_) hθ₀⟩
  have hκ := fun ℓ => (hsym ℓ).analytic
  let p : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) := (θ₀.1, (θ₀.2.1, 1), θ₀.2.2)
  have hp : scaleLin_sta κ (n : ℝ) p = ((n : ℝ)⁻¹ • θ₀.1, (θ₀.2.1, goodConn_sta n L), θ₀.2.2) :=
    Prod.ext rfl (Prod.ext (Prod.ext rfl (funext fun q => mul_one _)) rfl)
  have hinv : ∀ p : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)),
      scaleLin_sta κ (n : ℝ)⁻¹ (scaleLin_sta κ (n : ℝ) p) = p := by
    intro p
    refine Prod.ext ?_ (Prod.ext (Prod.ext rfl (funext fun q => ?_)) rfl)
    · show ((n : ℝ)⁻¹)⁻¹ • ((n : ℝ)⁻¹ • p.1) = p.1
      rw [smul_smul, inv_inv, mul_inv_cancel₀ hn', one_smul]
    · show (if q.1.2 = 0 then (n : ℝ)⁻¹ else 1) * ((if q.1.2 = 0 then (n : ℝ) else 1) * p.2.1.2 q)
        = p.2.1.2 q
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
      · rw [one_mul, one_mul]
  -- the two points have the same functional dimension
  have h1 : Skips.funDimOf (denseFam κ χ) p
      = Skips.funDimOf (denseFam κ χ) (scaleLin_sta κ (n : ℝ) p) :=
    Skips.funDimOf_eq_of_comp_of_section (s := scaleLin_sta κ (n : ℝ)⁻¹)
      (LinearMap.toContinuousLinearMap (scaleLin_sta κ (n : ℝ))).differentiableAt
      (LinearMap.toContinuousLinearMap (scaleLin_sta κ (n : ℝ)⁻¹)).differentiableAt (hinv p)
      (Filter.Eventually.of_forall fun q =>
        funext fun x => (denseFam_scale_sta κ χ hn' q x).symm)
      (Filter.Eventually.of_forall fun q =>
        funext fun x => (denseFam_scale_sta κ χ (inv_ne_zero hn') q x).symm)
  have h2 := funDimOf_add_finrank_flatOf (denseFam κ χ) p fun x =>
    (analyticOnNhd_denseFam hκ hχ x p (Set.mem_univ _)).differentiableAt
  have h3 := funDimOf_add_finrank_flatOf (denseFam κ χ) (scaleLin_sta κ (n : ℝ) p) fun x =>
    (analyticOnNhd_denseFam hκ hχ x _ (Set.mem_univ _)).differentiableAt
  have h4 : Module.finrank ℝ (flatOf (denseFam κ χ) (scaleLin_sta κ (n : ℝ) p))
      = Module.finrank ℝ (flatOf (denseFam κ χ) p) := by omega
  rw [hp] at h4
  exact h4

omit [DecidableEq T] in
/-- **Near a point `v₀`:** a property that holds at almost all parameters `v` holds at some `v`
where the flat directions of the dense network form a space of at most the dimension at `v₀`. -/
private theorem exists_near_sta {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] (hB : BorelSpace V) {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {c : V → ConnIdx L → ℝ} (hc : AnalyticOnNhd ℝ c Set.univ)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (D : Matrix d dOut ℝ) (v₀ : V) {Q : V → Prop}
    (hQ : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν, Q v) :
    ∃ v, Q v ∧ Module.finrank ℝ (flatOf (denseFam κ χ) ((E, (w, c v), D) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))))
      ≤ Module.finrank ℝ (flatOf (denseFam κ χ) ((E, (w, c v₀), D) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))) := by
  have hcont : Continuous fun v => ((E, (w, c v), D) :
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) :=
    continuous_const.prodMk ((continuous_const.prodMk
      (continuousOn_univ.1 hc.continuousOn)).prodMk continuous_const)
  have h1 := hcont.continuousAt.eventually (eventually_finrank_flatOf_le_sta (denseFam κ χ)
    (fun x => analyticOnNhd_denseFam hκ hχ x) ((E, (w, c v₀), D) :
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))))
  -- the points with the property are dense
  have h2 : Dense {v | Q v} := Measure.dense_of_ae (hQ Measure.addHaar inferInstance)
  obtain ⟨v, hv, hv'⟩ := h2.inter_nhds_nonempty h1
  exact ⟨v, hv, hv'⟩

/-! ### Generic conditions -/

/-- For generic `E` with `d_in ≥ d`, `E Y = 0` only for `Y = 0`. -/
private theorem generically_injective_sta (hIn : Fintype.card d ≤ Fintype.card dIn) :
    Generically fun E : Matrix dIn d ℝ => ∀ Y : Matrix d d ℝ, E * Y = 0 → Y = 0 := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hIn
  -- the determinant of `d` rows
  refine ⟨fun E => (E.submatrix φ id).det, ?_, ⟨Matrix.of fun i j => if i = φ j then 1 else 0, ?_⟩,
    fun E hE Y hY => ?_⟩
  · refine ContDiff.analyticOnNhd ?_
    simp only [Matrix.det_apply', Matrix.submatrix_apply]
    have h : ∀ i j, ContDiff ℝ ⊤ fun E : Matrix dIn d ℝ => E i j := fun i j =>
      (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j)
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)
  · have h1 : (Matrix.of fun (i : dIn) (j : d) => if i = φ j then (1 : ℝ) else 0).submatrix φ id
        = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, φ.injective.eq_iff, Matrix.one_apply,
        id_eq]
    dsimp only
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · have h1 : E.submatrix φ id * Y = 0 := by
      ext i j
      exact congrFun (congrFun hY (φ i)) j
    have h2 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hE)
    exact (h2.mul_right_eq_zero).1 h1

/-- Almost everywhere in a coordinate of the parameters is almost everywhere in the parameters. -/
private theorem ae_comp_sta {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] (hB : BorelSpace V) (l : P →ₗ[ℝ] V) (hl : Function.Surjective l)
    {Q : V → Prop} (hQ : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν, Q v) :
    ∀ᵐ p ∂μ, Q (l p) := by
  -- a measurable null set that contains the exceptions
  obtain ⟨t, ht, htm, ht0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hQ Measure.addHaar inferInstance))
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 : ∀ᵐ v ∂(Measure.addHaar : Measure V), v ∈ tᶜ := compl_mem_ae_iff.2 ht0
  refine ((ae_comp_linearMap_mem_iff l μ Measure.addHaar hl htm.compl).2 h1).mono fun p hp => ?_
  by_contra h
  exact hp (ht h)

/-! ### The theorem for connections that depend on parameters -/

omit [DecidableEq T] in
/-- **Theorem 4 for connections `C = c(v)`:** let `Dc(v)` have the rank `r` at almost every `v`,
with the rescalings of rates `ρ` in the image of `i₁` and `ρ'` in the image of `i₂` in its range,
and let the flat directions at one point have at most the dimension
`(dim v - r) + dim 𝔤 + layer symmetries + m₁ + m₂`. Then the functional dimension is
`dim θ + r - (dim 𝔤 + layer symmetries + m₁ + m₂)` at almost all parameters. -/
private theorem ae_funDimOf_connFam_sta {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] (hB : BorelSpace V) (κ : Fin L → LayerSpec T d)
    {sym : Fin L → ℕ} (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) {χ : HiddenNorm L} (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn) {c : V → ConnIdx L → ℝ}
    (hc : AnalyticOnNhd ℝ c Set.univ) (hne : ∀ q, ∃ v, c v q ≠ 0) (r : ℕ) {m₁ m₂ : ℕ}
    {i₁ : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)} {i₂ : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)}
    (h₁ : Function.Injective i₁) (h₂ : Function.Injective i₂) (hlast : ∀ s, i₂ s (Fin.last L) = 0)
    (hN : χ ≠ .none → ∀ s, i₂ s = 0)
    (hr : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ c v).toLinearMap) = r ∧
        ∀ s s', rescaleDir (c v) (i₁ s) (i₂ s') ∈ LinearMap.range (fderiv ℝ c v).toLinearMap)
    (θ₀ : NetParams d dIn dOut (LayerWts κ × V))
    (hθ₀ : Module.finrank ℝ (flatOf (connFam_sta κ χ c) θ₀) + r
      ≤ Module.finrank ℝ V + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ + (m₁ + m₂)))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × V))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (connFam_sta κ χ c) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ + (m₁ + m₂))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) + r := by
  classical
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hF := fun x : Matrix T dIn ℝ =>
    analyticOnNhd_connFam_sta (dOut := dOut) hκ hχ hc x
  -- the coordinates of the parameters
  let lE : NetParams d dIn dOut (LayerWts κ × V) →ₗ[ℝ] Matrix dIn d ℝ :=
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lw : ∀ ℓ, NetParams d dIn dOut (LayerWts κ × V) →ₗ[ℝ] (κ ℓ).Wt := fun ℓ =>
    { toFun := fun θ => θ.2.1.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lv : NetParams d dIn dOut (LayerWts κ × V) →ₗ[ℝ] V :=
    { toFun := fun θ => θ.2.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlv : Function.Surjective lv := fun v => ⟨(0, (0, v), 0), rfl⟩
  -- for generic weights `E` has rank `d`, the layers have their flat directions, no `C_kj` vanishes
  have hgE : Generically fun θ : NetParams d dIn dOut (LayerWts κ × V) =>
      ∀ Y : Matrix d d ℝ, θ.1 * Y = 0 → Y = 0 :=
    (generically_injective_sta hIn).comp_linearMap (LinearMap.toContinuousLinearMap lE)
      fun E => ⟨(E, 0, 0), rfl⟩
  have hgw : Generically fun θ : NetParams d dIn dOut (LayerWts κ × V) =>
      ∀ ℓ, ∃ W : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ W
        ∧ ∀ η ∈ W, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hsym ℓ).generic_flat.comp_linearMap
      (LinearMap.toContinuousLinearMap (lw ℓ))
      fun q => ⟨(0, (Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q, 0), 0),
        Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q⟩
  have hgC : Generically fun θ : NetParams d dIn dOut (LayerWts κ × V) =>
      ∀ q, c θ.2.1.2 q ≠ 0 := by
    have h : Generically fun v => ∀ q, c v q ≠ 0 := Generically.all fun q =>
      ⟨fun v => c v q, analyticOnNhd_pi_iff.1 hc q, hne q, fun _ h => h⟩
    exact h.comp_linearMap (LinearMap.toContinuousLinearMap lv) hlv
  filter_upwards [ae_funDimOf_ge μ (connFam_sta κ χ c) hF θ₀, ((hgE.and hgw).and hgC).ae μ,
    ae_comp_sta μ hB lv hlv hr] with θ hge hgen hrank
  obtain ⟨⟨hE, hw⟩, hC⟩ := hgen
  obtain ⟨hrk, hmem⟩ : Module.finrank ℝ (LinearMap.range (fderiv ℝ c θ.2.1.2).toLinearMap) = r ∧
    ∀ s s', rescaleDir (c θ.2.1.2) (i₁ s) (i₂ s')
      ∈ LinearMap.range (fderiv ℝ c θ.2.1.2).toLinearMap := hrank
  -- functional dimension and flat directions at `θ` and at `θ₀`
  have e1 := funDimOf_add_finrank_flatOf (connFam_sta κ χ c) θ fun x =>
    (hF x θ (Set.mem_univ _)).differentiableAt
  have e2 := funDimOf_add_finrank_flatOf (connFam_sta κ χ c) θ₀ fun x =>
    (hF x θ₀ (Set.mem_univ _)).differentiableAt
  -- the flat directions at `θ`
  have e3 := finrank_flatOf_connFam_sta hκ hχ hc θ
  have e4 := le_finrank_flatOf_denseFam_sta κ hsym hχ
    ((θ.1, (θ.2.1.1, c θ.2.1.2), θ.2.2) : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
    hE hC hw h₁ h₂ hlast hN _ hmem
  -- the number of parameters
  have e5 : Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × V))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) + Module.finrank ℝ V := by
    show Module.finrank ℝ (Matrix dIn d ℝ × (LayerWts κ × V) × Matrix d dOut ℝ)
      = Module.finrank ℝ (Matrix dIn d ℝ × LayerWts κ × Matrix d dOut ℝ) + Module.finrank ℝ V
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod]
    ring
  rw [hrk] at e3
  omega

/-- The rates of the rows when the readout row stays. -/
private def rowRates_sta (L : ℕ) : (Fin L → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ) where
  toFun s := Fin.snoc s 0
  map_add' s s' := by
    funext k
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · simp only [Pi.add_apply, Fin.snoc_last, add_zero]
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
  map_smul' r s := by
    funext k
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · simp only [Pi.smul_apply, Fin.snoc_last, smul_zero]
    · simp only [Pi.smul_apply, Fin.snoc_castSucc, RingHom.id_apply]

/-- **The rates of the rows** that are left when the readout row stays: `L` of them without
normalization, none under RMSNorm. -/
private theorem exists_rowRates_sta (χ : HiddenNorm L) :
    ∃ (m : ℕ) (i : (Fin m → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)), Function.Injective i
      ∧ (∀ s, i s (Fin.last L) = 0) ∧ (χ ≠ .none → ∀ s, i s = 0) ∧ L + 1 + m = connRho χ := by
  cases χ with
  | none =>
    refine ⟨L, rowRates_sta L, fun s s' h => funext fun ℓ => ?_, fun s => ?_,
      fun h => absurd rfl h, ?_⟩
    · have h1 : (Fin.snoc s 0 : Fin (L + 1) → ℝ) ℓ.castSucc
          = (Fin.snoc s' 0 : Fin (L + 1) → ℝ) ℓ.castSucc := congrFun h ℓ.castSucc
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
    · exact Fin.snoc_last (α := fun _ => ℝ) _ _
    · rw [connRho]
      ring
  | rms ε =>
    exact ⟨0, 0, fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- **The rates of the columns** when the column of the embedding stays. -/
private def colRates_sta (L : ℕ) : (Fin L → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ) where
  toFun s := Fin.cons 0 s
  map_add' s s' := by
    funext k
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · simp only [Pi.add_apply, Fin.cons_zero, add_zero]
    · simp only [Pi.add_apply, Fin.cons_succ]
  map_smul' r s := by
    funext k
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · simp only [Pi.smul_apply, Fin.cons_zero, smul_zero]
    · simp only [Pi.smul_apply, Fin.cons_succ, RingHom.id_apply]

/-- The end of the proof: `dim 𝒞_n - ϱ` is `e(n, L)` in the case (id) and `e(n, L) + L` in the case
(N). -/
private theorem staticRise_add_sta (χ : HiddenNorm L) (hn : 0 < n) :
    staticRise χ n + connRho χ = connDim n L := by
  rw [connDim_eq n L hn]
  cases χ with
  | none => rfl
  | rms ε =>
    show staticGain n L + L + (L + 1) = _
    ring

/-! ### Theorem 4 -/

/-- **Theorem 4 for abstract layers.** -/
theorem ae_funDimOf_staticFam (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (χ : HiddenNorm L) (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × StaticConn n L))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (staticFam κ χ n) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) + staticRise χ n := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hc := analyticOnNhd_staticConnFamily (n := n) (L := L)
  -- the network is the dense network with the connections `C(𝔭)`
  have hfam : staticFam (dIn := dIn) (dOut := dOut) κ χ n = connFam_sta κ χ staticConnFamily :=
    funext fun θ => funext fun x => staticFam_eq_denseFam κ χ θ x
  -- the good point: at `𝔭₀` the connections are `1` up to the rescaling of the first column
  obtain ⟨E, w, D, hgood⟩ := exists_good_sta (n := n) κ sym hχ hd hIn hOut hsym t hfree hn
  let p₀ : StaticConn n L := (fun _ => 1, fun _ => 1, fun _ => (n : ℝ)⁻¹ • 1)
  have hp₀ : staticConnFamily p₀ = goodConn_sta n L :=
    (staticConnFamily_one (L := L) (fun _ => 1, fun _ => (n : ℝ)⁻¹ • 1)).trans
      (connFamilyEnds_good_sta hn)
  have hne : ∀ q, ∃ p : StaticConn n L, staticConnFamily p q ≠ 0 := by
    refine fun q => ⟨p₀, ?_⟩
    rw [hp₀, goodConn_sta]
    split_ifs
    exacts [Nat.cast_ne_zero.2 hn.ne', one_ne_zero]
  -- "[…] the image of `DC(𝔭)` is therefore the tangent space of `𝒞_n` for almost all `𝔭`"
  have hrank := fun (ν : Measure (StaticConn n L)) (_ : ν.IsAddHaarMeasure) =>
    ae_rank_staticConnFamily hn hL ν
  -- near `𝔭₀` there is a point with this rank and with as few flat directions
  obtain ⟨p₁, hp₁, hle⟩ := exists_near_sta (borelSpace_staticConn n L) hκ hχ hc E w D p₀ hrank
  rw [hp₀] at hle
  obtain ⟨m₂, i₂, h₂, hlast, hN, hm₂⟩ := exists_rowRates_sta χ
  have hflat := finrank_flatOf_connFam_sta hκ hχ hc
    ((E, (w, p₁), D) : NetParams d dIn dOut (LayerWts κ × StaticConn n L))
  have hrise := staticRise_add_sta χ hn
  rw [hfam]
  refine (ae_funDimOf_connFam_sta (borelSpace_staticConn n L) κ hsym hχ hIn hc hne (connDim n L)
    (i₁ := LinearMap.id) (i₂ := i₂) Function.injective_id h₂ hlast hN
    (fun ν hν => (hrank ν hν).mono fun p hp => ⟨hp.1, fun s s' => hp.2 _ _⟩)
    ((E, (w, p₁), D) : NetParams d dIn dOut (LayerWts κ × StaticConn n L)) ?_ μ).mono
    fun θ hθ => by omega
  -- the flat directions there
  rw [← hp₁.1]
  refine hflat.le.trans (Nat.add_le_add_left ((Submodule.finrank_mono inf_le_left).trans
    (hle.trans (hgood.trans ?_))) _)
  rw [hm₂]

/-- The network with static hyper-connections whose mixing matrices have rows and columns that add
up to `1`, as a family of functions of its parameters. -/
noncomputable def dsFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ)
    (θ : NetParams d dIn dOut (LayerWts κ × DSConn n L)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  staticFam κ χ n ((θ.1, (θ.2.1.1, dsToStatic θ.2.1.2), θ.2.2) :
    NetParams d dIn dOut (LayerWts κ × StaticConn n L)) x

omit [DecidableEq T] in
/-- **The constraint `C_{L+1,0} = n` costs one flat direction:** the rescaling of the first column
is flat for the dense network and moves `C_{L+1,0} ≠ 0`, so the flat directions whose `Ċ` lies in a
space with `Ċ_{L+1,0} = 0` have at least one dimension less. -/
private theorem finrank_corner_sta {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos)
    (θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (hθ : θ.2.1.2 (cornerIdx L) ≠ 0)
    (R : Submodule ℝ (ConnIdx L → ℝ)) (hR : ∀ Cd ∈ R, Cd (cornerIdx L) = 0) :
    Module.finrank ℝ (flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ
        ⊓ R.comap (connProj κ) : Submodule ℝ _) + 1
      ≤ Module.finrank ℝ (flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ) := by
  classical
  -- the direction `Ė = -E`, `Ċ_k0 = C_k0`
  let ρ : Fin (L + 1) → ℝ := fun j => if j = 0 then 1 else 0
  let η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) :=
    (θ.1 * (0 : Matrix d d ℝ) - ρ 0 • θ.1, (0, rescaleDir θ.2.1.2 ρ 0),
      -((0 : Matrix d d ℝ) * θ.2.2))
  have hη : η ∈ flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ := by
    refine mem_flatOf_denseFam_sta κ hκ hχ θ η (Submodule.zero_mem _) (ρ := ρ) (ρ' := 0)
      (fun _ => rfl) rfl rfl rfl rfl fun ℓ v => ?_
    have h1 : ρ ℓ.succ = 0 := ite_eq_right (Fin.succ_ne_zero ℓ)
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ) 0 + _ = _
    rw [h1, map_zero, Matrix.mul_zero, Matrix.mul_zero, Pi.zero_apply, zero_smul, zero_smul,
      sub_zero, map_zero, add_zero]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)
  rw [← h] at hη
  -- its component at `C_{L+1,0}`
  have h2 : (ρ 0 - 0) * θ.2.1.2 (cornerIdx L) = 0 := hR _ hη.2
  have h3 : ρ 0 = 1 := ite_eq_left rfl
  rw [h3, sub_zero, one_mul] at h2
  exact hθ h2

/-- **Theorem 4, the last sentence, for abstract layers:** the same functional dimension with mixing
matrices whose rows and columns add up to `1`. The doubly stochastic matrices with positive entries,
`a_ℓ ∈ (0, 1)^n` and `b_ℓ ∈ (0, 2)^n` form an open set of these parameters, so the statement holds
at almost all of them. -/
theorem ae_funDimOf_dsFam (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (χ : HiddenNorm L) (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    (hn : 0 < n) (μ : Measure (NetParams d dIn dOut (LayerWts κ × DSConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (dsFam κ χ n) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) + staticRise χ n := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hc := analyticOnNhd_dsConnFamily (n := n) (L := L)
  -- the network is the dense network with the connections `C(𝔭)`
  have hfam : dsFam (dIn := dIn) (dOut := dOut) κ χ n = connFam_sta κ χ dsConnFamily :=
    funext fun θ => funext fun x => staticFam_eq_denseFam κ χ _ x
  -- the good point: "they are at `a'_k = 𝟏^⊤`, `b'_j = 𝟏/n`, where `C` is the family `(1, …, 1)`
  -- rescaled by `λ_0 = n`"
  obtain ⟨E, w, D, hgood⟩ := exists_good_sta (n := n) κ sym hχ hd hIn hOut hsym t hfree hn
  let p₀ : DSConn n L := (fun _ => 1, fun _ => idSums hn, fun _ => (n : ℝ)⁻¹ • 1)
  have hp₀ : dsConnFamily p₀ = goodConn_sta n L :=
    (dsConnFamily_idSums (L := L) hn (fun _ => 1, fun _ => (n : ℝ)⁻¹ • 1)).trans
      (connFamilyEnds_good_sta hn)
  have hne : ∀ q, ∃ p : DSConn n L, dsConnFamily p q ≠ 0 := by
    refine fun q => ⟨p₀, ?_⟩
    rw [hp₀, goodConn_sta]
    split_ifs
    exacts [Nat.cast_ne_zero.2 hn.ne', one_ne_zero]
  -- "the image of the derivative of `C` is, at almost all parameters, the tangent space of
  -- `𝒞_n ∩ {C_{L+1,0} = n}`"
  have hrank := fun (ν : Measure (DSConn n L)) (_ : ν.IsAddHaarMeasure) =>
    ae_rank_dsConnFamily hn ν
  obtain ⟨p₁, hp₁, hle⟩ := exists_near_sta (borelSpace_dsConn n L) hκ hχ hc E w D p₀ hrank
  rw [hp₀] at hle
  obtain ⟨m₂, i₂, h₂, hlast, hN, hm₂⟩ := exists_rowRates_sta χ
  have hflat := finrank_flatOf_connFam_sta hκ hχ hc
    ((E, (w, p₁), D) : NetParams d dIn dOut (LayerWts κ × DSConn n L))
  -- "The symmetries tangent to `C_{L+1,0} = n` have one dimension less"
  have hcorner := finrank_corner_sta hκ hχ
    ((E, (w, dsConnFamily p₁), D) : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
    (by
      show dsConnFamily p₁ (cornerIdx L) ≠ 0
      rw [dsConnFamily_corner hn]
      exact Nat.cast_ne_zero.2 hn.ne')
    (LinearMap.range (fderiv ℝ dsConnFamily p₁).toLinearMap)
    (by
      rintro _ ⟨v, rfl⟩
      exact fderiv_dsConnFamily_corner hn p₁ v)
  have hrise := staticRise_add_sta χ hn
  have hpos : 1 ≤ connDim n L := by
    rw [← hp₁.1]
    exact Nat.le_add_left _ _
  have hcols0 : ∀ s, colRates_sta L s 0 = 0 := fun s => rfl
  have hcols : Function.Injective (colRates_sta L) := fun s s' h => funext fun ℓ => by
    have h1 : (Fin.cons 0 s : Fin (L + 1) → ℝ) ℓ.succ = (Fin.cons 0 s' : Fin (L + 1) → ℝ) ℓ.succ :=
      congrFun h ℓ.succ
    rwa [Fin.cons_succ, Fin.cons_succ] at h1
  rw [hfam]
  refine (ae_funDimOf_connFam_sta (borelSpace_dsConn n L) κ hsym hχ hIn hc hne (connDim n L - 1)
    (i₁ := colRates_sta L) (i₂ := i₂) hcols h₂ hlast hN
    (fun ν hν => (hrank ν hν).mono fun p hp => ⟨Nat.eq_sub_of_add_eq hp.1, fun s s' =>
      hp.2 _ _ ((hcols0 s).trans (hlast s').symm)⟩)
    ((E, (w, p₁), D) : NetParams d dIn dOut (LayerWts κ × DSConn n L)) ?_ μ).mono
    fun θ hθ => by omega
  -- the flat directions there
  rw [← Nat.eq_sub_of_add_eq hp₁.1]
  refine hflat.le.trans (Nat.add_le_add_left ?_ _)
  have h2 := hcorner.trans (hle.trans hgood)
  refine Nat.le_of_succ_le_succ (h2.trans ?_)
  rw [← hm₂]
  omega

end HyperLatent
