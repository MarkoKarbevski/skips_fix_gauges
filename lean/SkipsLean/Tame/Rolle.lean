import SkipsLean.Tame.Crossings
import SkipsLean.Tame.Fibers

/-!
# The theorem of Khovanskii and Rolle

`F : ℝ^{n+1} → ℝ^n` and `h : ℝ^{n+1} → ℝ` are real-analytic, and at every zero of `h` its
derivative is `ω`, where `ω` is an analytic field of covectors. The number of the nondegenerate
solutions of `F = 0`, `h = 0` is bounded by the numbers of nondegenerate solutions of two systems
without `h`: the system of Lagrange of `F`, and the system `F = v`, `J = s`, where `J` is the
determinant of the matrix with the rows `DF_1, …, DF_n, ω`.

The proof: a finite set of nondegenerate solutions of `F = 0`, `h = 0` moves to solutions of
`F = e`, `h = 0`, for every small `e`. For almost every `e` the fiber `F = e` is a regular curve
with at most `N₁` connected pieces (`Fibers.lean`), and for almost every small `δ > 0` all
solutions of `F = e`, `J = ± δ` are nondegenerate, by Sard's theorem. On each piece Rolle's
theorem on a curve (`Crossings.lean`) applies, with the field `X` whose entries are the cofactors
of the last row.
-/

namespace Skips

/-- The point of `ℝ^{Option ι}` with the entry `a` at `none` and the entries `v` at the others. -/
def consOption {ι : Type*} (a : ℝ) (v : ι → ℝ) : Option ι → ℝ := fun b => b.elim a v

/-- The determinant of the matrix whose rows are the derivatives of the entries of `F` and, at
`none`, the covector `w`. -/
noncomputable def jacobianWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (Option ι → ℝ) → ι → ℝ) (w : (Option ι → ℝ) → Option ι → ℝ) (p : Option ι → ℝ) : ℝ :=
  (Matrix.of fun a b : Option ι =>
    a.elim (w p b) fun i => fderiv ℝ F p (Pi.single b 1) i).det

section Helpers

open MeasureTheory Set Filter Topology

/-- Sard's theorem: almost every value of an analytic map is regular. -/
private lemma ae_regular_rol {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] {g : E → κ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    ∀ᵐ v : κ → ℝ, ∀ x, g x = v → Function.Surjective (fderiv ℝ g x) := by
  have h := sardCriticalValues E (κ → ℝ) volume g hg
  refine ae_iff.2 (measure_mono_null (fun v hv => ?_) h)
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨x, hx, hs⟩ := hv
  exact ⟨x, hs, hx⟩

/-- Fubini: a property of almost every point of `ℝ^{Option ι}` holds, for almost every `e`, at
almost every point with the entries `e`. -/
private lemma ae_ae_consOption_rol {ι : Type*} [Fintype ι] {P : (Option ι → ℝ) → Prop}
    (h : ∀ᵐ v, P v) : ∀ᵐ e : ι → ℝ, ∀ᵐ δ : ℝ, P (consOption δ e) := by
  have h0 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd fun _ : Option ι => ℝ).symm
      ((volume : Measure (ι → ℝ)).prod (volume : Measure ℝ)) volume :=
    ⟨MeasurableEquiv.measurable _,
      Measure.pi_map_piOptionEquivProd (ι := ι) (fun _ : Option ι => (volume : Measure ℝ))⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (h0.quasiMeasurePreserving.ae h)] with e he
  filter_upwards [he] with δ hδ
  have h1 : (MeasurableEquiv.piOptionEquivProd fun _ : Option ι => ℝ).symm (e, δ) =
      consOption δ e := by
    funext b; cases b <;> rfl
  rw [← h1]; exact hδ

/-- Finitely many regular zeros of `Φ` in an open set `O` move to as many solutions of `Φ = v` in
`O`, for all small `v`. -/
private lemma eventually_solutions_rol {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] {Φ : E → κ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (A : Finset E)
    (hA : ∀ p ∈ A, Φ p = 0 ∧ Function.Surjective (fderiv ℝ Φ p)) {O : Set E} (hO : IsOpen O)
    (hAO : ∀ p ∈ A, p ∈ O) :
    ∀ᶠ v in 𝓝 (0 : κ → ℝ), ∃ B : Finset E, B.card = A.card ∧ ∀ q ∈ B, q ∈ O ∧ Φ q = v := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- disjoint neighbourhoods of the zeros
  obtain ⟨U, hU, hdis⟩ := A.finite_toSet.t2_separation
  have h1 : ∀ p ∈ A, ∀ᶠ v in 𝓝 (0 : κ → ℝ), ∃ q, q ∈ U p ∧ q ∈ O ∧ Φ q = v := by
    intro p hp
    have h2 : HasStrictFDerivAt Φ (fderiv ℝ Φ p) p :=
      hΦ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
    have h3 := h2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hA p hp).2)
    rw [(hA p hp).1] at h3
    rw [← h3]
    refine mem_of_superset (image_mem_map (((hU p).2.inter hO).mem_nhds ⟨(hU p).1, hAO p hp⟩)) ?_
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨q, hq1, hq2, rfl⟩
  filter_upwards [(Filter.eventually_all_finset A).2 h1] with v hv
  choose! q hq using hv
  refine ⟨A.image q, Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_, fun y hy => ?_⟩
  · by_contra hne
    refine Set.disjoint_left.1 (hdis hp hp' hne) (hq p hp).1 ?_
    have h4 := (hq p' hp').1
    rw [← hpp] at h4; exact h4
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    exact (hq p hp).2

/-- `card_le_encard_abs_eq_add_one` for a map to `ℝ^ι`. -/
private lemma card_le_rol {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (hE : Module.finrank ℝ E = Fintype.card ι + 1)
    {F : E → ι → ℝ} (hF : ContDiff ℝ 1 F) {e : ι → ℝ}
    (hreg : ∀ p, F p = e → Function.Surjective (fderiv ℝ F p)) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXF : ∀ p, fderiv ℝ F p (X p) = 0) (hX0 : ∀ p, F p = e → X p ≠ 0) {h J : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hJ : Continuous J)
    (hJh : ∀ p, F p = e → h p = 0 → J p = fderiv ℝ h p (X p)) {C : Set E} (hC : IsPreconnected C)
    (hCF : ∀ p ∈ C, F p = e) (A : Finset E) (hAC : ∀ p ∈ A, p ∈ C) (hA : ∀ p ∈ A, h p = 0) {δ : ℝ}
    (hδ : 0 < δ) (hAJ : ∀ p ∈ A, δ < |J p|) :
    (A.card : ℕ∞) ≤ {p | F p = e ∧ |J p| = δ}.encard + 1 := by
  -- number the coordinates
  let L : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι).symm).toContinuousLinearEquiv
  have hL : ∀ p, L (F p) = L e ↔ F p = e := fun p => L.injective.eq_iff
  have hD : ∀ p v, fderiv ℝ (fun q => L (F q)) p v = L (fderiv ℝ F p v) := fun p v =>
    DFunLike.congr_fun (L.comp_fderiv (f := F) (x := p)) v
  have h1 := card_le_encard_abs_eq_add_one hE (F := fun q => L (F q)) (L.contDiff.comp hF)
    (e := L e) (fun p hp w => by
      obtain ⟨v, hv⟩ := hreg p ((hL p).1 hp) (L.symm w)
      exact ⟨v, by rw [hD, hv, L.apply_symm_apply]⟩) hX
    (fun p => by rw [hD, hXF, map_zero]) (fun p hp => hX0 p ((hL p).1 hp)) hh hJ
    (fun p hp => hJh p ((hL p).1 hp)) hC (fun p hp => (hL p).2 (hCF p hp)) A hAC hA hδ hAJ
  simpa only [hL] using h1

end Helpers

section Jacobian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant is linear in the last row. -/
private lemma sum_mul_jacobianWith_rol (F : (Option ι → ℝ) → ι → ℝ) (p u : Option ι → ℝ) :
    ∑ b, u b * jacobianWith F (fun _ => Pi.single b 1) p = jacobianWith F (fun _ => u) p := by
  let A : Matrix (Option ι) (Option ι) ℝ :=
    Matrix.of fun a b => a.elim 0 fun i => fderiv ℝ F p (Pi.single b 1) i
  have key : ∀ u : Option ι → ℝ,
      jacobianWith F (fun _ => u) p = Matrix.cramer A.transpose u none := by
    intro u
    rw [Matrix.cramer_transpose_apply]
    refine congrArg Matrix.det ?_
    ext a b
    cases a
    · simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, A]
  simp only [key]
  rw [LinearMap.pi_apply_eq_sum_univ (Matrix.cramer A.transpose) u, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (fun j => if b = j then (1 : ℝ) else 0) = Pi.single b 1 := by
    funext j; by_cases hj : b = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [hb]; rfl

/-- The derivatives of the entries of `F` vanish on the field of the cofactors. -/
private lemma jacobianWith_row_rol (F : (Option ι → ℝ) → ι → ℝ) (p : Option ι → ℝ) (i : ι) :
    jacobianWith F (fun _ b => fderiv ℝ F p (Pi.single b 1) i) p = 0 :=
  Matrix.det_zero_of_row_eq (i := none) (j := some i) (by simp) (by funext b; rfl)

/-- A covector evaluated at the field of the cofactors is the determinant with that last row. -/
private lemma apply_cofactors_rol (F : (Option ι → ℝ) → ι → ℝ) (p : Option ι → ℝ)
    (l : (Option ι → ℝ) →L[ℝ] ℝ) :
    l (fun b => jacobianWith F (fun _ => Pi.single b 1) p) =
      jacobianWith F (fun _ b => l (Pi.single b 1)) p := by
  rw [← sum_mul_jacobianWith_rol]
  have h := LinearMap.pi_apply_eq_sum_univ (l : (Option ι → ℝ) →ₗ[ℝ] ℝ)
    (fun b => jacobianWith F (fun _ => Pi.single b 1) p)
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  have hb : (fun j => if b = j then (1 : ℝ) else 0) = Pi.single b 1 := by
    funext j; by_cases hj : b = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [hb, smul_eq_mul, mul_comm]; rfl

/-- The determinant is not zero when the linear map with the rows `w` and `DF` is injective. -/
private lemma jacobianWith_ne_zero_rol {F : (Option ι → ℝ) → ι → ℝ} {p u : Option ι → ℝ}
    (hinj : ∀ v : Option ι → ℝ, ∑ b, u b * v b = 0 → fderiv ℝ F p v = 0 → v = 0) :
    jacobianWith F (fun _ => u) p ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hv (hinj v ?_ ?_)
  · have h1 := congrFun hMv none
    simpa [Matrix.mulVec, dotProduct] using h1
  · funext i
    have h1 := congrFun hMv (some i)
    have h2 := LinearMap.pi_apply_eq_sum_univ (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) i).comp (fderiv ℝ F p) : (Option ι → ℝ) →L[ℝ] ℝ) :
        (Option ι → ℝ) →ₗ[ℝ] ℝ) v
    refine h2.trans (Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h1)
    have hb : (fun j => if b = j then (1 : ℝ) else 0) = Pi.single b 1 := by
      funext j; by_cases hj : b = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    rw [hb, smul_eq_mul, mul_comm]; rfl

/-- The field of the cofactors does not vanish at a regular point of `F`. -/
private lemma cofactors_ne_zero_rol {F : (Option ι → ℝ) → ι → ℝ} {p : Option ι → ℝ}
    (hs : Function.Surjective (fderiv ℝ F p)) :
    (fun b => jacobianWith F (fun _ => Pi.single b 1) p) ≠ 0 := by
  -- the kernel of `DF(p)` is a line, spanned by `ξ`
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ F p : (Option ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_option] at h1
  obtain ⟨ξ, hξ, hspan⟩ := finrank_eq_one_iff'.1 (Nat.add_left_cancel h1)
  -- the determinant with the last row `ξ` is not zero
  have h2 : jacobianWith F (fun _ => (ξ : Option ι → ℝ)) p ≠ 0 := by
    refine jacobianWith_ne_zero_rol fun v hv hFv => ?_
    obtain ⟨c, hc⟩ := hspan ⟨v, hFv⟩
    have hc' : ∀ b, v b = c * (ξ : Option ι → ℝ) b := fun b =>
      (congrFun (congrArg Subtype.val hc) b).symm
    have h3 : c * ∑ b, (ξ : Option ι → ℝ) b * (ξ : Option ι → ℝ) b = 0 := by
      rw [← hv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hc' b]; ring
    have h4 : ∑ b, (ξ : Option ι → ℝ) b * (ξ : Option ι → ℝ) b ≠ 0 := fun h5 => hξ <| by
      refine Subtype.ext (funext fun b => ?_)
      exact mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).1 h5 b (Finset.mem_univ b))
    funext b
    rw [hc' b, (mul_eq_zero.1 h3).resolve_right h4, zero_mul]; rfl
  intro h0
  refine h2 ?_
  rw [← sum_mul_jacobianWith_rol]
  exact Finset.sum_eq_zero fun b _ => by rw [show jacobianWith F (fun _ => Pi.single b 1) p = 0 from
    congrFun h0 b, mul_zero]

/-- The determinant is an analytic function. -/
private lemma analyticOnNhd_jacobianWith_rol {F : (Option ι → ℝ) → ι → ℝ}
    {w : (Option ι → ℝ) → Option ι → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (hw : AnalyticOnNhd ℝ w Set.univ) : AnalyticOnNhd ℝ (jacobianWith F w) Set.univ := by
  have h1 : jacobianWith F w = fun p => ∑ σ : Equiv.Perm (Option ι), ((σ.sign : ℤ) : ℝ) *
      ∏ b, (Matrix.of fun a b : Option ι =>
        a.elim (w p b) fun i => fderiv ℝ F p (Pi.single b 1) i) (σ b) b := by
    funext p; exact Matrix.det_apply' _
  rw [h1]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun b _ => ?_)
  cases σ b with
  | none => exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) b
      ).analyticOnNhd Set.univ).comp hw fun _ _ => Set.mem_univ _
  | some i =>
    let M : ((Option ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single b (1 : ℝ)))
    exact (M.analyticOnNhd Set.univ).comp hF.fderiv fun _ _ => Set.mem_univ _

omit [DecidableEq ι] in
/-- A map to `ℝ^{Option ι}` is analytic when its two parts are. -/
private lemma analyticOnNhd_consOption_rol {F : (Option ι → ℝ) → ι → ℝ} {g : (Option ι → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun p => consOption (g p) (F p)) Set.univ := by
  refine AnalyticOnNhd.pi fun a => ?_
  cases a with
  | none => exact hg
  | some i => exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
      ).analyticOnNhd Set.univ).comp hF fun _ _ => Set.mem_univ _

omit [DecidableEq ι] in
/-- The derivative of a map to `ℝ^{Option ι}`, by its two parts. -/
private lemma fderiv_consOption_rol {F : (Option ι → ℝ) → ι → ℝ} {g : (Option ι → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) (p v : Option ι → ℝ) :
    fderiv ℝ (fun p => consOption (g p) (F p)) p v =
      consOption (fderiv ℝ g p v) (fderiv ℝ F p v) := by
  have hF' := ((hF p (Set.mem_univ p)).differentiableAt).hasFDerivAt
  have hg' := ((hg p (Set.mem_univ p)).differentiableAt).hasFDerivAt
  have h1 : HasFDerivAt (fun p => consOption (g p) (F p))
      (ContinuousLinearMap.pi fun a : Option ι =>
        a.elim (fderiv ℝ g p) fun i => (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ι => ℝ) i).comp (fderiv ℝ F p)) p := by
    refine hasFDerivAt_pi.2 fun a => ?_
    cases a with
    | none => exact hg'
    | some i => exact hasFDerivAt_pi'.1 hF' i
  rw [h1.fderiv]
  funext a; cases a <;> rfl

end Jacobian

/-- **The theorem of Khovanskii and Rolle.** -/
theorem encard_nondegZeros_le_of_rolle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (Option ι → ℝ) → ι → ℝ} {h : (Option ι → ℝ) → ℝ} {w : (Option ι → ℝ) → Option ι → ℝ}
    (hF : AnalyticOnNhd ℝ F Set.univ) (hh : AnalyticOnNhd ℝ h Set.univ)
    (hw : AnalyticOnNhd ℝ w Set.univ)
    (hwh : ∀ p, h p = 0 → ∀ b, fderiv ℝ h p (Pi.single b 1) = w p b) {N₁ N₂ : ℕ}
    (h₁ : ∀ v, (nondegZeros (lagrange F) v).encard ≤ N₁)
    (h₂ : ∀ v, (nondegZeros (fun p => consOption (jacobianWith F w p) (F p)) v).encard ≤ N₂) :
    (nondegZeros (fun p => consOption (h p) (F p)) 0).encard ≤ N₁ * (2 * N₂ + 1) := by
  classical
  have hF1 : ContDiff ℝ 1 F := contDiffOn_univ.1 (hF.contDiffOn uniqueDiffOn_univ)
  have hh1 : ContDiff ℝ 1 h := contDiffOn_univ.1 (hh.contDiffOn uniqueDiffOn_univ)
  -- `J` is the determinant, `X` the field of the cofactors of its last row
  set J : (Option ι → ℝ) → ℝ := jacobianWith F w with hJdef
  have hJa : AnalyticOnNhd ℝ J Set.univ := analyticOnNhd_jacobianWith_rol hF hw
  have hJc : Continuous J := continuousOn_univ.1 hJa.continuousOn
  let X : (Option ι → ℝ) → Option ι → ℝ := fun p b => jacobianWith F (fun _ => Pi.single b 1) p
  have hXa : AnalyticOnNhd ℝ X Set.univ := AnalyticOnNhd.pi fun b =>
    analyticOnNhd_jacobianWith_rol hF analyticOnNhd_const
  have hX1 : ContDiff ℝ 1 X := contDiffOn_univ.1 (hXa.contDiffOn uniqueDiffOn_univ)
  have hXF : ∀ p, fderiv ℝ F p (X p) = 0 := fun p => funext fun i =>
    (apply_cofactors_rol F p ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (fderiv ℝ F p))).trans (jacobianWith_row_rol F p i)
  have hJh : ∀ p, h p = 0 → J p = fderiv ℝ h p (X p) := fun p hp => by
    refine Eq.trans ?_ (apply_cofactors_rol F p (fderiv ℝ h p)).symm
    have hw' : (fun b => fderiv ℝ h p (Pi.single b 1)) = w p := funext (hwh p hp)
    show jacobianWith F (fun _ => w p) p = _
    rw [← hw']
  -- the square systems `Φ = (h, F)` and `Ψ = (J, F)`
  have hΦa := analyticOnNhd_consOption_rol hF hh
  have hΦ1 : ContDiff ℝ 1 fun p => consOption (h p) (F p) :=
    contDiffOn_univ.1 (hΦa.contDiffOn uniqueDiffOn_univ)
  have hΨa := analyticOnNhd_consOption_rol hF hJa
  -- it is enough to bound the finite sets of nondegenerate zeros of `Φ`
  by_contra hlt
  have hle : ((N₁ * (2 * N₂ + 1) + 1 : ℕ) : ℕ∞) ≤
      (nondegZeros (fun p => consOption (h p) (F p)) 0).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.1 hlt)
  obtain ⟨T, hTs, hTc⟩ := Set.exists_subset_encard_eq hle
  have hTf : T.Finite := Set.finite_of_encard_eq_coe hTc
  obtain ⟨A, rfl⟩ := hTf.exists_finset_coe
  have hAc : A.card = N₁ * (2 * N₂ + 1) + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hTc; exact_mod_cast hTc
  -- the determinant is not zero at these points
  have hAJ : ∀ p ∈ A, J p ≠ 0 := by
    intro p hp
    obtain ⟨h0, hinj, -⟩ := hTs hp
    have hp0 : h p = 0 := congrFun h0 none
    refine jacobianWith_ne_zero_rol (u := w p) fun v hv hFv => ?_
    have h5 : fderiv ℝ h p v = 0 := by
      have h6 := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ h p : (Option ι → ℝ) →ₗ[ℝ] ℝ) v
      refine h6.trans (Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hv)
      have hb : (fun j => if b = j then (1 : ℝ) else 0) = Pi.single b 1 := by
        funext j; by_cases hj : b = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [hb, smul_eq_mul, mul_comm, ← hwh p hp0 b]; rfl
    refine hinj ?_
    rw [map_zero, fderiv_consOption_rol hF hh, h5, hFv]
    funext a; cases a <;> rfl
  -- a lower bound of `|J|` on them
  obtain ⟨δ₀, hδ₀, hAδ⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ p ∈ A, δ₀ < |J p| := by
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p₀, hp₀, hmin⟩ := A.exists_min_image (fun p => |J p|) hne
    have h7 : 0 < |J p₀| := abs_pos.2 (hAJ p₀ hp₀)
    exact ⟨|J p₀| / 2, half_pos h7, fun p hp => (half_lt_self h7).trans_le (hmin p hp)⟩
  -- the zeros move to solutions of `F = e`, `h = 0` with `|J| > δ₀`, for small `e`
  have hO : IsOpen {p : Option ι → ℝ | δ₀ < |J p|} := isOpen_lt continuous_const hJc.abs
  have hmove := eventually_solutions_rol hΦ1 A
    (fun p hp => ⟨(hTs hp).1, (hTs hp).2.2⟩) hO hAδ
  have hcons : Filter.Tendsto (fun e : ι → ℝ => consOption (0 : ℝ) e) (nhds 0) (nhds 0) := by
    have h8 : Continuous fun e : ι → ℝ => consOption (0 : ℝ) e := by
      refine continuous_pi fun a => ?_
      cases a with
      | none => exact continuous_const
      | some i => exact continuous_apply i
    have h9 := h8.tendsto 0
    rwa [show consOption (0 : ℝ) (0 : ι → ℝ) = 0 from funext fun a => by cases a <;> rfl] at h9
  -- a small `e` that is good for the fibers of `F`, and for `Ψ` with almost every `δ`
  have hgood := (ae_isUnionOfConnected_fiber hF N₁ h₁).and
    ((ae_regular_rol hF).and (ae_ae_consOption_rol (ae_regular_rol hΨa)))
  obtain ⟨e, ⟨⟨C, hC, hCU⟩, hreg, hδe⟩, B, hBc, hB⟩ :=
    (MeasureTheory.Measure.dense_of_ae hgood).inter_nhds_nonempty (hcons.eventually hmove)
  -- a small `δ` that is good for `Ψ`, together with `-δ`
  have hδe' := (MeasureTheory.Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)).quasiMeasurePreserving.ae hδe
  obtain ⟨δ, ⟨hδ0, hδδ⟩, hr₁, hr₂⟩ :=
    (MeasureTheory.Measure.dense_of_ae (hδe.and hδe')).inter_open_nonempty _ isOpen_Ioo
      (Set.nonempty_Ioo.2 hδ₀)
  -- `F = e`, `|J| = δ` has at most `2 N₂` solutions
  have hcount : {p | F p = e ∧ |J p| = δ}.encard ≤ ((2 * N₂ : ℕ) : ℕ∞) := by
    have hsub : {p | F p = e ∧ |J p| = δ} ⊆
        nondegZeros (fun p => consOption (J p) (F p)) (consOption δ e) ∪
          nondegZeros (fun p => consOption (J p) (F p)) (consOption (-δ) e) := by
      rintro p ⟨hp, hpJ⟩
      rcases (abs_eq hδ0.le).1 hpJ with hJp | hJp
      · have hv : consOption (J p) (F p) = consOption δ e := by rw [hp, hJp]
        have hs := hr₁ p hv
        exact Or.inl ⟨hv, LinearMap.injective_iff_surjective.2 hs, hs⟩
      · have hv : consOption (J p) (F p) = consOption (-δ) e := by rw [hp, hJp]
        have hs := hr₂ p hv
        exact Or.inr ⟨hv, LinearMap.injective_iff_surjective.2 hs, hs⟩
    refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
    refine (add_le_add (h₂ _) (h₂ _)).trans (le_of_eq ?_)
    push_cast; ring
  -- Rolle's theorem on each connected piece of the curve
  have hpiece : ∀ j, (B.filter fun q => q ∈ C j).card ≤ 2 * N₂ + 1 := by
    intro j
    have h10 := card_le_rol (E := Option ι → ℝ) (δ := δ)
      (by rw [Module.finrank_pi, Fintype.card_option]) hF1 hreg hX1 hXF
      (fun p hp => cofactors_ne_zero_rol (hreg p hp)) hh1 hJc (fun p _ hp => hJh p hp) (hC j)
      (fun p hp => by
        have h11 : p ∈ F ⁻¹' {e} := hCU ▸ Set.mem_iUnion.2 ⟨j, hp⟩
        exact h11)
      (B.filter fun q => q ∈ C j) (fun p hp => (Finset.mem_filter.1 hp).2)
      (fun p hp => congrFun (hB p (Finset.mem_filter.1 hp).1).2 none) hδ0
      (fun p hp => hδδ.trans (hB p (Finset.mem_filter.1 hp).1).1)
    have h12 := h10.trans (add_le_add_left hcount 1)
    exact_mod_cast h12
  -- the sum over the pieces
  have hcover : B ⊆ Finset.univ.biUnion fun j => B.filter fun q => q ∈ C j := by
    intro q hq
    have h13 : q ∈ F ⁻¹' {e} := funext fun i => congrFun (hB q hq).2 (some i)
    rw [hCU] at h13
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h13
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hq, hj⟩⟩
  have hsum : B.card ≤ N₁ * (2 * N₂ + 1) :=
    calc B.card ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ j : Fin N₁, (B.filter fun q => q ∈ C j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N₁, (2 * N₂ + 1) := Finset.sum_le_sum fun j _ => hpiece j
      _ = N₁ * (2 * N₂ + 1) := by simp
  omega

end Skips
