import LinearHybrid.Words.Finite
import LinearHybrid.Words.Motion

/-!
# The first layer of a network that reads words

Paper, proof of Theorem 10, "Words with free numbers", "From words to functions" and "The count":
the parts of the proof are put together for a layer with output gates.

* `singleRow_id`, `singleRow_rmsGroups`: the identity and an RMSNorm on groups of channels have the
  property `SingleRow`.
* `WordWeights.readsWordsAt`: weights with the properties `WordWeights` have the property
  `ReadsWordsAt`.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### The maps of the rows -/

section Rows

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] in
/-- The identity on every row. -/
theorem singleRow_id : SingleRow fun x : J → ℝ => x where
  odd _ := rfl
  single k y l hl := by
    show (Pi.single k y : J → ℝ) l = 0
    exact Pi.single_eq_of_ne hl _
  ride ϑ _ x := by rw [fderiv_fun_id]; rfl

/-- **An RMSNorm on groups of channels.** For rows with one entry that is not zero, the equation of
the last condition holds only for `ϑ = 0`. -/
theorem singleRow_rmsGroups {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hε : ∀ b, 0 < ε b) : SingleRow (rmsGroups grp ε) where
  odd x := by
    funext j
    show (Real.sqrt ((∑ l with grp l = grp j, (-x l) ^ 2) / _ + _))⁻¹ * -x j = -(_ * x j)
    simp only [neg_sq, mul_neg]
  single k y l hl := by
    show _ * (Pi.single k y : J → ℝ) l = 0
    rw [Pi.single_eq_of_ne hl, mul_zero]
  ride ϑ h x := by
    -- all `ϑ_k` vanish
    have h0 : ϑ = 0 := by
      funext k
      obtain ⟨y, hy, hy0⟩ : ∃ y : ℝ, fderiv ℝ (rmsGroups grp ε) (Pi.single k y)
          (Pi.single k (ϑ k * y)) k = ϑ k * rmsGroups grp ε (Pi.single k y) k ∧ y ≠ 0 := by
        have h1 := ((h k).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : {y : ℝ | y ≠ 0} ∈ 𝓝[≠] 0)
        exact h1.exists
      have hsum : ∀ f : J → ℝ, (∀ l, l ≠ k → f l = 0) → ∑ l with grp l = grp k, f l = f k := by
        intro f hf
        refine Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩)
          fun l _ hl => hf l hl
      have hm : (0 : ℝ) < ((Finset.univ.filter fun l => grp l = grp k).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩⟩)
      have hn := rmsGroups_pos grp hε (Pi.single k y) k
      rw [fderiv_rmsGroups hε] at hy
      unfold rmsGroups at hy
      rw [hsum (fun l => (Pi.single k y : J → ℝ) l ^ 2) (fun l hl => by
        rw [Pi.single_eq_of_ne hl]; ring), hsum (fun l => (Pi.single k y : J → ℝ) l
          * (Pi.single k (ϑ k * y) : J → ℝ) l) (fun l hl => by
            rw [Pi.single_eq_of_ne hl, zero_mul])] at hy
      rw [hsum (fun l => (Pi.single k y : J → ℝ) l ^ 2) (fun l hl => by
        rw [Pi.single_eq_of_ne hl]; ring)] at hn
      simp only [Pi.single_eq_same] at hy hn
      generalize ((Finset.univ.filter fun l => grp l = grp k).card : ℝ) = M at hm hy hn
      have hs := inv_ne_zero (Real.sqrt_pos.2 hn).ne'
      have h2 : ϑ k * y - (y ^ 2 / M + ε (grp k))⁻¹ * (y * (ϑ k * y) / M) * y = ϑ k * y :=
        mul_left_cancel₀ hs (by rw [hy]; ring)
      have h3 : (y ^ 2 / M + ε (grp k))⁻¹ * (y * (ϑ k * y) / M) * y = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_right hy0
      have h5 := (mul_eq_zero.1 h4).resolve_left (inv_ne_zero hn.ne')
      have h6 := (div_eq_zero_iff.1 h5).resolve_right hm.ne'
      have h7 := (mul_eq_zero.1 h6).resolve_left hy0
      exact (mul_eq_zero.1 h7).resolve_right hy0
    subst h0
    have h1 : (fun j => (0 : J → ℝ) j * x j) = 0 := funext fun j => zero_mul _
    rw [h1, map_zero]
    exact funext fun j => (zero_mul _).symm

end Rows

/-! ### Injective linear maps near a point -/

/-- **A family of linear maps** that is continuous in a parameter and injective at one parameter is
injective near it. -/
theorem eventually_injective {P U E : Type*} [TopologicalSpace P] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : P → U →ₗ[ℝ] E) {p₀ : P}
    (hA : ∀ u, ContinuousAt (fun p => A p u) p₀) (h : Function.Injective (A p₀)) :
    ∀ᶠ p in 𝓝 p₀, Function.Injective (A p) := by
  classical
  obtain ⟨L, hL⟩ := (A p₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  let b := Module.finBasis ℝ U
  -- the determinant of `L ∘ A p`
  have h1 : ContinuousAt (fun p => (LinearMap.toMatrix b b (L ∘ₗ A p)).det) p₀ := by
    have h2 : ∀ i j, ContinuousAt (fun p => LinearMap.toMatrix b b (L ∘ₗ A p) i j) p₀ := by
      intro i j
      have h3 : (fun p => LinearMap.toMatrix b b (L ∘ₗ A p) i j)
          = fun p => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ L) (A p (b j)) :=
        funext fun p => by
          rw [LinearMap.toMatrix_apply]
          rfl
      rw [h3]
      exact (ContinuousLinearMap.continuous _).continuousAt.comp (hA (b j))
    simp only [Matrix.det_apply']
    exact tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun i _ => h2 _ _)
  have h2 : (LinearMap.toMatrix b b (L ∘ₗ A p₀)).det ≠ 0 := by
    rw [hL, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [h1.eventually_ne h2] with p hp
  have h3 : LinearMap.ker (L ∘ₗ A p) = ⊥ := by
    have h4 : IsUnit (LinearMap.det (L ∘ₗ A p)) := by
      rw [isUnit_iff_ne_zero, ← LinearMap.det_toMatrix b]
      exact hp
    exact LinearMap.ker_eq_bot.2 (LinearEquiv.ofIsUnitDet (f := L ∘ₗ A p) (v := b) (v' := b) (by
      rw [LinearMap.det_toMatrix]
      exact h4)).injective
  exact fun x y hxy => LinearMap.ker_eq_bot.1 h3 (congrArg L hxy)

/-! ### The weights of the first layer -/

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d] [DecidableEq T] [DecidableEq J]
  {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ} {χ : Normalization}
  {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ} {y : d → ℝ}

omit [Fintype T] [Fintype J] [DecidableEq T] [DecidableEq J] in
/-- A gate whose number is `0` lets nothing through and does not move. -/
private theorem gate_zero (a : Act) (μ z : ℝ) : a.level z 0 = 0 ∧ a.slope μ z 0 = 0 := by
  cases a
  · exact ⟨rfl, zero_mul _⟩
  · refine ⟨mul_zero _, ?_⟩
    show μ * 0 + z * (0 * (1 - 0)) = 0
    ring

omit [Fintype T] [DecidableEq T] in
/-- **With closed gates the first layer is the identity:** the state `h_1` is `h`, and it moves as
`h` does. -/
private theorem skipMap_closed (hm1 : SingleRow (m 1)) (r : Rest T d) (h w : Matrix T d ℝ) :
    skipMap K G a m χ θ φ Ω r (1, h, 0) (w, 0, 0) = fderiv ℝ r.B h w := by
  have h0 : m 1 0 = 0 := by
    have h1 := hm1.odd 0
    rw [neg_zero] at h1
    exact self_eq_neg.1 h1
  have h1 : stepNum K G a χ θ φ (1, h, 0) = 0 := by
    funext t j
    show a.level _ 0 * _ = 0
    rw [(gate_zero a 1 _).1, zero_mul]
  have h2 : ∀ x, gatedMove K G a θ φ 1 (χ.map h) 0 x = 0 := by
    intro x
    funext t j
    rw [gatedMove_apply]
    show a.slope 1 _ 0 * _ + 1 * (a.level _ 0 * _) = 0
    rw [(gate_zero a 1 _).1, (gate_zero a 1 _).2, zero_mul, zero_mul, mul_zero, add_zero]
  have h3 : onRows (m 1) (0 : Matrix T J ℝ) = 0 := funext fun t => h0
  have h4 : skipOut K G a m χ θ φ Ω (1, h, 0) = h := by
    show h + onRows (m 1) (stepNum K G a χ θ φ (1, h, 0)) * Ω = h
    rw [h1, h3, Matrix.zero_mul, add_zero]
  have h5 : skipMove K G a m χ θ φ Ω (1, h, 0) (w, 0) = w := by
    show (1 : ℝ) • w + (rowsMove (m 1) (stepNum K G a χ θ φ (1, h, 0))
        (gatedMove K G a θ φ 1 (χ.map h) 0 _) * Ω
      + (1 : ℝ) • (onRows (m 1) (stepNum K G a χ θ φ (1, h, 0)) * (0 : Matrix J d ℝ))) = w
    rw [h2, map_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, add_zero, one_smul]
  show fderiv ℝ r.B (skipOut K G a m χ θ φ Ω (1, h, 0)) (skipMove K G a m χ θ φ Ω (1, h, 0) (w, 0))
    + (1 : ℝ) • r.R _ 0 = _
  rw [h4, h5, map_zero, smul_zero, add_zero]

/-- **Weights with the properties `WordWeights` have the property `ReadsWordsAt`.** -/
theorem WordWeights.readsWordsAt [Nonempty T] {s : LayerSpec T d} {extra : ℕ}
    (hw : WordWeights K G χ θ φ Ω y) (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m)
    (hm1 : SingleRow (m 1)) (F : GatedForm s K G a m extra)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (hF : Function.Surjective (F.dir 1 Ω))
    (hF' : extra ≤ Module.finrank ℝ (LinearMap.ker (F.dir 1 Ω)))
    (h0 : (∀ x, AnalyticAt ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (0, x))
      ∨ ∀ i : T × J, ∃ x : d → ℝ, K.val θ (Matrix.of fun _ => x) i.1 i.2 ≠ 0) :
    ReadsWordsAt s χ (F.wt 1 θ φ Ω) := by
  classical
  refine ⟨y, fun r hr hinj₀ => ?_⟩
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  -- a ball of word vectors and of numbers of the gates
  have e1 : ∀ᶠ h in 𝓝 (Matrix.of fun _ => y : Matrix T d ℝ),
      Function.Injective (fderiv ℝ r.B h) :=
    eventually_injective (fun h : Matrix T d ℝ => (fderiv ℝ r.B h).toLinearMap) (fun u =>
      (analyticAt_fderiv_apply (b := fun h : Matrix T d ℝ => h) (hr.output _
        (Set.mem_univ _)) analyticAt_id (analyticAt_const (v := u))).continuousAt) hinj₀
  have e2 : ∀ᶠ h in 𝓝 (Matrix.of fun _ => y : Matrix T d ℝ),
      ∀ t j, 0 < (χ.map h * G.col φ) t j := by
    refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
    refine (analyticOnNhd_gateArg hχ (G.col φ) t j _
      (Set.mem_univ _)).continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨c, hc, hcy⟩ := exists_map_const (T := T) hχ y
    show 0 < (χ.map (Matrix.of fun _ => y : Matrix T d ℝ) * G.col φ) t j
    rw [hcy]
    have h1 : ((Matrix.of fun t => c t • y : Matrix T d ℝ) * G.col φ) t j
        = c t * (y ᵥ* G.col φ) j := by
      show ((c t • y) ᵥ* G.col φ) j = _
      rw [smul_vecMul]
      rfl
    rw [h1]
    exact mul_pos (hc t) (hw.pos j)
  have e3 : ∀ᶠ p in 𝓝 ((Matrix.of fun _ => y, 0) : Matrix T d ℝ × (T × J → ℝ)),
      ∀ w, skipMap K G a m χ θ φ Ω r (1, p.1, p.2) (w, 0, 0) = 0 → w = 0 := by
    let A : Matrix T d ℝ × (T × J → ℝ) → Matrix T d ℝ →ₗ[ℝ] r.Y := fun p =>
      (skipMap K G a m χ θ φ Ω r (1, p.1, p.2)) ∘ₗ LinearMap.inl ℝ _ _
    have h1 : ∀ᶠ p in 𝓝 ((Matrix.of fun _ => y, 0) : Matrix T d ℝ × (T × J → ℝ)),
        Function.Injective (A p) := by
      refine eventually_injective A (fun u => ?_) ?_
      · have h2 := analyticAt_skipMap (G := G) (a := a) (φ := φ) (Ω := Ω) (θ := θ) hχ hK hr
          (p := (1, Matrix.of fun _ => y, 0)) (fun t => hm.analyticAt 1 _ (Or.inl one_ne_zero))
            (u, 0, 0)
        exact (h2.comp_of_eq (f := fun p : Matrix T d ℝ × (T × J → ℝ) => ((1 : ℝ), p))
          (analyticAt_const.prod analyticAt_id) rfl).continuousAt
      · intro w w' hww
        have h2 : ∀ w, A (Matrix.of fun _ => y, 0) w = fderiv ℝ r.B (Matrix.of fun _ => y) w :=
          fun w => skipMap_closed hm1 r _ w
        rw [h2, h2] at hww
        exact hinj₀ hww
    exact h1.mono fun p hp w hw => hp (hw.trans (map_zero _).symm)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ (h : Matrix T d ℝ) (ς : T × J → ℝ),
      (∀ t, h t ∈ Metric.ball y ρ) → (∀ i, |ς i| < ρ) →
      (Function.Injective (fderiv ℝ r.B h) ∧ (∀ t j, 0 < (χ.map h * G.col φ) t j))
        ∧ ∀ w, skipMap K G a m χ θ φ Ω r (1, h, ς) (w, 0, 0) = 0 → w = 0 := by
    have h1 := ((continuous_fst.tendsto ((Matrix.of fun _ => y, 0) :
      Matrix T d ℝ × (T × J → ℝ))).eventually (e1.and e2)).and e3
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨ρ, hρ, fun h ς hh hς => h2 (h, ς) ?_⟩
    refine Metric.mem_ball.2 (max_lt ((dist_pi_lt_iff hρ).2 hh) ((dist_pi_lt_iff hρ).2 fun i => ?_))
    show dist (ς i) 0 < ρ
    rw [Real.dist_0_eq_abs]
    exact hς i
  -- the words are pairs of a word vector and of small numbers of the gates
  let X : Type := {x : (d → ℝ) × (J → ℝ) // x.1 ∈ Metric.ball y ρ ∧ ∀ j, |x.2 j| < ρ}
  have hX : Nonempty X := ⟨⟨(y, 0), Metric.mem_ball_self hρ, fun j => by
    show |(0 : ℝ)| < ρ
    rwa [abs_zero]⟩⟩
  let M : Type := ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U
  let e : (V : Type) → ((V → d → ℝ) × M) ≃ₗ[ℝ] (Matrix V d ℝ × M) := fun V =>
    { toFun := fun p => (Matrix.of p.1, p.2)
      invFun := fun p => (fun v => p.1 v, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A : (T → X) → ((T → d → ℝ) × M) →ₗ[ℝ] r.Y := fun c =>
    (skipMap K G a m χ θ φ Ω r (1, Matrix.of fun t => (c t).1.1, fun i => (c i.1).1.2 i.2)) ∘ₗ
      (e T).toLinearMap
  have hA : ∀ (x : X) (δ : d → ℝ), A (fun _ => x) (fun _ => δ, 0) = 0 → δ = 0 := by
    intro x δ hδ
    have h1 := (hball (Matrix.of fun _ => x.1.1) (fun i => x.1.2 i.2) (fun _ => x.2.1)
      fun i => x.2.2 i.2).2 (Matrix.of fun _ => δ) hδ
    exact congrFun h1 t₀
  -- what is flat for all states, for a motion `h Z` of the state
  let L : Matrix T d ℝ → (Matrix d d ℝ × M) →ₗ[ℝ] r.Y := fun h =>
    (skipMap K G a m χ θ φ Ω r (1, h, fun i => Real.sigmoid ((χ.map h * G.col φ) i.1 i.2))) ∘ₗ
      LinearMap.prodMap
        { toFun := fun Z => h * Z
          map_add' := fun Z Z' => Matrix.mul_add h Z Z'
          map_smul' := fun c Z => Matrix.mul_smul h c Z } LinearMap.id
  let P : Submodule ℝ (Matrix d d ℝ × M) := ⨅ h, LinearMap.ker (L h)
  have hP : ∀ x, x ∈ P ↔ ∀ h, L h x = 0 := fun x => Submodule.mem_iInf _
  have hN : ∀ (δ : X → d → ℝ) (η : M), (∀ c : T → X, A c (fun t => δ (c t), η) = 0) →
      η ∈ P.map (LinearMap.snd ℝ (Matrix d d ℝ) M) := by
    rintro δ ⟨η, u⟩ hδ
    let δ' : (d → ℝ) → (J → ℝ) → d → ℝ := fun e ς =>
      if h : e ∈ Metric.ball y ρ ∧ ∀ j, |ς j| < ρ then δ ⟨(e, ς), h⟩ else 0
    obtain ⟨Z, hZ⟩ := hw.exists_basisChange (a := a) (m := m) hχ hK hm hm1 hr hρ
      (fun h hh => ((hball h 0 hh fun _ => by
        show |(0 : ℝ)| < ρ
        rwa [abs_zero]).1).1)
      (fun h hh => ((hball h 0 hh fun _ => by
        show |(0 : ℝ)| < ρ
        rwa [abs_zero]).1).2) (η := η) (u := u) (δ := δ') fun h ς hh hς => by
          have h1 := hδ fun t => ⟨(h t, fun j => ς (t, j)), hh t, fun j => hς (t, j)⟩
          have h2 : (Matrix.of fun t => δ' (h t) fun j => ς (t, j) : Matrix T d ℝ)
              = Matrix.of fun t => δ ⟨(h t, fun j => ς (t, j)), hh t, fun j => hς (t, j)⟩ :=
            funext fun t => dite_eq_left ⟨hh t, fun j => hς (t, j)⟩
          rw [h2]
          exact h1
    exact ⟨(Z, η, u), (hP _).2 hZ, rfl⟩
  -- finitely many words are enough
  obtain ⟨n₀, hn₀⟩ := exists_words_finrank_le A hA hN
  refine ⟨max n₀ 1, fun V _ _ hV => ?_⟩
  have hV0 : Nonempty V := Fintype.card_pos_iff.1 (lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans hV))
  obtain ⟨w, hw'⟩ := hn₀ V ((le_max_left _ _).trans hV)
  -- with free numbers of the gates
  have h1 : Module.finrank ℝ (LinearMap.ker (tableMap K G a m χ θ φ Ω r V
      (1, Matrix.of fun v => (w v).1.1, fun i => (w i.1).1.2 i.2)))
        ≤ Module.finrank ℝ (P.map (LinearMap.snd ℝ (Matrix d d ℝ) M)) := by
    have h2 := hw' ((LinearMap.ker (tableMap K G a m χ θ φ Ω r V
      (1, Matrix.of fun v => (w v).1.1, fun i => (w i.1).1.2 i.2))).map (e V).symm.toLinearMap) ?_
    · rwa [LinearEquiv.finrank_map_eq (e V).symm] at h2
    · rintro _ ⟨x, hx, rfl⟩ c
      exact congrFun (LinearMap.mem_ker.1 hx) c
  -- with the true numbers of the gates
  obtain ⟨E, lam, h2⟩ := F.exists_table hs hχ hK hm hr hw.pos hw.rates h0 h1
  refine ⟨E, F.wt lam θ φ Ω, h2.trans ?_⟩
  -- the count of the pairs of equation (13)
  let Λ : (Matrix d d ℝ × s.Wt × r.U) →ₗ[ℝ] Matrix d d ℝ × M :=
    LinearMap.id.prodMap ((F.dir 1 Ω).prodMap LinearMap.id)
  have h3 : ∀ x : Matrix d d ℝ × s.Wt × r.U, x ∈ (r.skip s χ (F.wt 1 θ φ Ω)).pairs ↔ Λ x ∈ P := by
    rintro ⟨Z, η, u⟩
    refine Iff.trans ?_ (hP _).symm
    refine forall_congr' fun h => ?_
    have h4 := F.skip_eq hs hχ hr one_pos θ φ Ω h (h * Z) η u
    rw [one_smul] at h4
    simp only [inv_one, one_mul] at h4
    exact Eq.congr h4 rfl
  let g : (r.skip s χ (F.wt 1 θ φ Ω)).pairs →ₗ[ℝ] P :=
    { toFun := fun x => ⟨Λ x.1, (h3 _).1 x.2⟩
      map_add' := fun x x' => Subtype.ext (map_add Λ x.1 x'.1)
      map_smul' := fun c x => Subtype.ext (map_smul Λ c x.1) }
  have hg : Function.Surjective g := by
    rintro ⟨⟨Z, η, u⟩, hx⟩
    obtain ⟨η', rfl⟩ := hF η
    exact ⟨⟨(Z, η', u), (h3 _).2 hx⟩, rfl⟩
  have h4 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top] at h4
  have h5 : Module.finrank ℝ (LinearMap.ker (F.dir 1 Ω)) ≤ Module.finrank ℝ (LinearMap.ker g) := by
    have h6 : ∀ x : LinearMap.ker (F.dir 1 Ω), Λ (0, (x : s.Wt), 0) = 0 := fun x =>
      Prod.ext rfl (Prod.ext (LinearMap.mem_ker.1 x.2) rfl)
    let f : LinearMap.ker (F.dir 1 Ω) →ₗ[ℝ] LinearMap.ker g :=
      { toFun := fun x => ⟨⟨(0, (x : s.Wt), 0),
            (h3 _).2 ((congrArg (· ∈ P) (h6 x)).mpr P.zero_mem)⟩,
          LinearMap.mem_ker.2 (Subtype.ext (h6 x))⟩
        map_add' := fun x x' => Subtype.ext (Subtype.ext
          (Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)))
        map_smul' := fun c x => Subtype.ext (Subtype.ext
          (Prod.ext (smul_zero _).symm (Prod.ext rfl (smul_zero _).symm))) }
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x x' hx => Subtype.ext ?_
    exact congrArg (fun z : LinearMap.ker g => (z.1.1.2.1 : s.Wt)) hx
  have h6 := Submodule.finrank_map_le (LinearMap.snd ℝ (Matrix d d ℝ) M) P
  omega

end LinearHybrid
