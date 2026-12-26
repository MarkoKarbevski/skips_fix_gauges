import LinearHybrid.Layers.GatedStep
import LinearHybrid.Layers.Varies

/-!
# Good weights exist

The step of the proof of Theorem 4 asks for weights of the layer with several properties at the same
time (`GoodWeights`). Each of them holds at some weights, and then at generic ones, because the maps
are analytic. So one choice of the weights has all of them.

* `exists_rates_and`: the arguments of the gates have rates that tell them apart (positive and
  linearly independent over the rational numbers) together with any generic property.
* `generically_goodCore`: the properties of the core.
* `exists_push_of_spans`: proof of Theorem 4, (G1), softmax attention with an output gate: "let `ς`
  be one large number at all gates […] `-ς^{-2} ẏ_t` tends to `∑_j (v̇_t w'_j) (v_t w_j) ω_j`. For
  almost all weights this is not zero for `v̇_t ≠ 0`, because the heads have at least `d` channels."
  This argument needs only that the columns of the gates span the space of the rows.
* `exists_push_of_sees`: (G1) for linear attention: "choose the numbers such that the gates […]
  stand still" and "The row `y_t` depends only on the rows `v_1, …, v_t`, so this map is block
  triangular".
* `exists_goodWeights`: all properties together.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Rates -/

/-- **Rates that tell the gates apart, together with a generic property:** if numbers `c_j(p)` that
are analytic in `p` are positive and linearly independent over the rational numbers at some `p₀`,
then they are so at some point with the generic property. -/
theorem exists_rates_and {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Fintype J] {c : P → J → ℝ}
    (hc : ∀ j, AnalyticOnNhd ℝ (fun p => c p j) Set.univ) {p₀ : P} (hpos : ∀ j, 0 < c p₀ j)
    (hind : LinearIndependent ℚ (c p₀)) {Q : P → Prop} (hQ : Generically Q) :
    ∃ p, Q p ∧ (∀ j, 0 < c p j) ∧ LinearIndependent ℚ (c p) := by
  let _ : MeasurableSpace P := borel P
  have _ : BorelSpace P := ⟨rfl⟩
  -- no relation with integers holds at almost every point
  have hk : ∀ k : J → ℤ, ∀ᵐ p ∂(Measure.addHaar : Measure P),
      k ≠ 0 → ∑ j, (k j : ℝ) * c p j ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · exact Eventually.of_forall fun p h => absurd hk h
    have h1 : ∑ j, (k j : ℝ) * c p₀ j ≠ 0 := by
      intro h2
      refine hk (funext fun j => ?_)
      have h3 := Fintype.linearIndependent_iff.1 hind (fun j => (k j : ℚ)) (by
        rw [← h2]
        exact Finset.sum_congr rfl fun j _ => by rw [Rat.smul_def, Rat.cast_intCast]) j
      exact_mod_cast h3
    have h2 := Skips.measure_zeroSet_of_analytic (Measure.addHaar : Measure P)
      (Finset.analyticOnNhd_fun_sum Finset.univ fun j _ =>
        (analyticOnNhd_const (v := (k j : ℝ))).mul (hc j)) ⟨p₀, h1⟩
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) h2
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hp
    exact hp.2
  have h1 : ∀ᵐ p ∂(Measure.addHaar : Measure P), Q p ∧ LinearIndependent ℚ (c p) := by
    filter_upwards [hQ.ae (Measure.addHaar : Measure P), ae_all_iff.2 hk] with p hp1 hp2
    refine ⟨hp1, ?_⟩
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
    intro k hk0
    by_contra hne
    refine hp2 k (fun h => hne fun j => by rw [h]; rfl) ?_
    simpa only [zsmul_eq_mul] using hk0
  -- the numbers are positive near `p₀`
  have h2 : IsOpen {p | ∀ j, 0 < c p j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuousOn_univ.1 (hc j).continuousOn)
  obtain ⟨p, hp, hpos'⟩ := (Measure.dense_of_ae h1).exists_mem_open h2 ⟨p₀, hpos⟩
  exact ⟨p, hp.1, hpos', hp.2⟩

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-! ### The core -/

section CoreProps

variable {K : Core T J} {m : ℝ → (J → ℝ) → J → ℝ}

/-- **What the step uses of the weights of the core** (see `GoodWeights`). -/
structure GoodCore (K : Core T J) (m : ℝ → (J → ℝ) → J → ℝ) (θ : K.Wt d) (s₁ : ℕ) : Prop where
  pairs : Module.finrank ℝ (K.pairs θ) ≤ s₁
  value : ∀ i : T × J, ∃ v, K.val θ v i.1 i.2 ≠ 0
  varies : ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j
  passes : ∃ Ξ : K.pairs θ →ₗ[ℝ] (J → ℝ), ∀ (x : K.pairs θ) (t : T) (f : J → ℝ),
    fderiv ℝ (m 1) f (fun j => (x : K.Wt d × (T → J → ℝ)).2 t j * f j) = fun j => Ξ x j * m 1 f j

/-- The numbers of a core at a fixed input are analytic in the weights. -/
theorem Core.Analytic.val_left (hK : K.Analytic) (v : Matrix T d ℝ) :
    AnalyticOnNhd ℝ (fun θ : K.Wt d => K.val θ v) Set.univ := fun θ _ =>
  (hK.val (θ, v) (Set.mem_univ _)).comp_of_eq (f := fun θ : K.Wt d => (θ, v))
    (analyticAt_id.prod analyticAt_const) rfl

/-- The motion of the numbers at a fixed input is analytic in the weights. -/
theorem Core.Analytic.dot_left (hK : K.Analytic) (v : Matrix T d ℝ) (η : K.Wt d) :
    AnalyticOnNhd ℝ (fun θ : K.Wt d => K.dot θ v η) Set.univ := fun θ hθ =>
  analyticAt_fderiv_apply (hK.val_left v θ hθ) analyticAt_id analyticAt_const

/-- At generic weights the pairs of equation (8) form a space of dimension at most `s₁`, if they do
so at some weights. -/
theorem generically_pairs_le (hK : K.Analytic) {s₁ : ℕ} {θ₀ : K.Wt d}
    (h : Module.finrank ℝ (K.pairs θ₀) ≤ s₁) :
    Generically fun θ : K.Wt d => Module.finrank ℝ (K.pairs θ) ≤ s₁ := by
  let L : K.Wt d → Matrix T d ℝ → (K.Wt d × (T → J → ℝ)) →ₗ[ℝ] Matrix T J ℝ := fun θ v =>
    { toFun := fun x => K.dot θ v x.1 - Matrix.of fun t j => x.2 t j * K.val θ v t j
      map_add' := fun x y => funext fun t => funext fun j => by
        show K.dot θ v (x.1 + y.1) t j - (x.2 t j + y.2 t j) * K.val θ v t j
          = (K.dot θ v x.1 t j - x.2 t j * K.val θ v t j)
            + (K.dot θ v y.1 t j - y.2 t j * K.val θ v t j)
        rw [map_add, Matrix.add_apply]
        ring
      map_smul' := fun c x => funext fun t => funext fun j => by
        show K.dot θ v (c • x.1) t j - c * x.2 t j * K.val θ v t j
          = c * (K.dot θ v x.1 t j - x.2 t j * K.val θ v t j)
        rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        ring }
  have h1 : ∀ θ, commonKer (L θ) = K.pairs θ := by
    intro θ
    refine Submodule.ext fun x => mem_commonKer.trans ⟨fun hx v t j => ?_, fun hx v => ?_⟩
    · exact sub_eq_zero.1 (congrFun (congrFun (hx v) t) j)
    · exact funext fun t => funext fun j => sub_eq_zero.2 (hx v t j)
  have h2 := generically_finrank_commonKer_le L (fun v x θ hθ => analyticAt_matrix fun t j =>
    (analyticAt_entry (hK.dot_left v x.1 θ hθ) t j).fun_sub
      (analyticAt_const.fun_mul (analyticAt_entry (hK.val_left v θ hθ) t j))) θ₀
  refine h2.mono fun θ hθ => ?_
  rw [h1, h1] at hθ
  exact hθ.trans h

/-- At generic weights no number vanishes for all inputs, if this holds at some weights. -/
theorem generically_value (hK : K.Analytic) {θ₀ : K.Wt d}
    (h : ∀ i : T × J, ∃ v, K.val θ₀ v i.1 i.2 ≠ 0) :
    Generically fun θ : K.Wt d => ∀ i : T × J, ∃ v, K.val θ v i.1 i.2 ≠ 0 := by
  refine Generically.all fun i => ?_
  obtain ⟨v, hv⟩ := h i
  exact ⟨fun θ => K.val θ v i.1 i.2, fun θ hθ => analyticAt_entry (hK.val_left v θ hθ) i.1 i.2,
    ⟨θ₀, hv⟩, fun θ hθ => ⟨v, hθ⟩⟩

/-- At generic weights every channel depends on earlier tokens. -/
theorem generically_varies (hK : K.Analytic) (h : K.Varies d) : Generically fun θ : K.Wt d =>
    ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j := by
  refine Generically.all fun j => ?_
  obtain ⟨θ₀, t, v, v', hv, h0, h1⟩ := h j
  refine ⟨fun θ => K.val θ v t j - K.val θ v' t j, fun θ hθ =>
    (analyticAt_entry (hK.val_left v θ hθ) t j).fun_sub
      (analyticAt_entry (hK.val_left v' θ hθ) t j), ⟨θ₀, ?_⟩,
        fun θ hθ => ⟨t, v, v', hv, sub_ne_zero.1 hθ⟩⟩
  show K.val θ₀ v t j - K.val θ₀ v' t j ≠ 0
  rw [h0, zero_sub]
  exact neg_ne_zero.2 h1

/-- **The properties of the core for a layer with `f_t = g_t ⊙ p_t`.** The core has `s₁` symmetries,
with numbers `ϑ_j` that do not depend on the token, and no others. So all pairs of equation (8) have
such numbers. -/
theorem generically_goodCore [Nonempty T] {s₁ : ℕ} (hK : K.Symmetric d s₁) (hKr : K.Rigid d s₁)
    (hvar : K.Varies d) : Generically fun θ : K.Wt d => GoodCore K (fun _ x => x) θ s₁ := by
  obtain ⟨θ₀, hθ₀, hval⟩ := hKr
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine (((generically_pairs_le hK.analytic hθ₀).and hK.generic).and
    ((generically_value hK.analytic fun i => hval i.1 i.2).and
      (generically_varies hK.analytic hvar))).mono fun θ hθ => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
  refine ⟨h1, h3, h4, (LinearMap.proj t₀ ∘ₗ LinearMap.snd ℝ _ _) ∘ₗ (K.pairs θ).subtype,
    fun x t f => ?_⟩
  -- the pairs with numbers that do not depend on the token are all pairs
  let g : K.constPairs θ →ₗ[ℝ] K.pairs θ :=
    { toFun := fun x => ⟨((x : K.Wt d × (J → ℝ)).1, fun _ => (x : K.Wt d × (J → ℝ)).2),
        fun v t j => x.2 v t j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun x y hxy => by
    have e1 : (g x : K.Wt d × (T → J → ℝ)).1 = (g y : K.Wt d × (T → J → ℝ)).1 := by rw [hxy]
    have e2 : (g x : K.Wt d × (T → J → ℝ)).2 t₀ = (g y : K.Wt d × (T → J → ℝ)).2 t₀ := by rw [hxy]
    exact Subtype.ext (Prod.ext e1 e2)
  have hs : Function.Surjective g := by
    have e1 := LinearMap.finrank_le_finrank_of_injective hg
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm e1 (h1.trans h2))).1 hg
  obtain ⟨y, rfl⟩ := hs x
  show fderiv ℝ (fun x : J → ℝ => x) f _ = _
  rw [fderiv_fun_id]
  rfl

/-- **The properties of the core for a layer with a normalization after the gate.** There are `s₁`
directions along which the numbers of the core do not move, and no other pairs of equation (8). So
all pairs have the numbers `ϑ = 0`. -/
theorem generically_goodCore_fixed {s₁ : ℕ} (hK : K.Fixed d s₁) (hKr : K.Rigid d s₁)
    (hvar : K.Varies d) : Generically fun θ : K.Wt d => GoodCore K m θ s₁ := by
  obtain ⟨θ₀, hθ₀, hval⟩ := hKr
  refine (((generically_pairs_le hK.analytic hθ₀).and hK.generic).and
    ((generically_value hK.analytic fun i => hval i.1 i.2).and
      (generically_varies hK.analytic hvar))).mono fun θ hθ => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
  refine ⟨h1, h3, h4, 0, fun x t f => ?_⟩
  let g : K.still θ →ₗ[ℝ] K.pairs θ :=
    { toFun := fun x => ⟨((x : K.Wt d), 0), fun v t j => by
        have h1 : K.dot θ v (x : K.Wt d) = 0 := x.2 v
        show K.dot θ v (x : K.Wt d) t j = 0 * _
        rw [h1, zero_mul]
        rfl⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero (0 : T → J → ℝ)).symm)
      map_smul' := fun c _ => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  have hg : Function.Injective g := fun x y hxy => by
    have e1 : (g x : K.Wt d × (T → J → ℝ)).1 = (g y : K.Wt d × (T → J → ℝ)).1 := by rw [hxy]
    exact Subtype.ext e1
  have hs : Function.Surjective g := by
    have e1 := LinearMap.finrank_le_finrank_of_injective hg
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm e1 (h1.trans h2))).1 hg
  obtain ⟨y, rfl⟩ := hs x
  have h5 : (fun j => ((g y : K.pairs θ) : K.Wt d × (T → J → ℝ)).2 t j * f j) = 0 :=
    funext fun j => zero_mul (f j)
  rw [h5, map_zero]
  exact funext fun j => (zero_mul _).symm

end CoreProps

/-! ### (G1): numbers at which the output sees all motions of the input -/

/-- A generic matrix `Ω` with at least `d` columns' worth of rows is injective on the image of an
injective map from `ℝ^d`. -/
theorem generically_injective_vecMul {A : (d → ℝ) →ₗ[ℝ] (J → ℝ)} (hA : Function.Injective A) :
    Generically fun Ω : Matrix J d ℝ => Function.Injective fun x => A x ᵥ* Ω := by
  classical
  obtain ⟨L, hL⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  -- the matrix of a left inverse
  let Ω₀ : Matrix J d ℝ := Matrix.of fun j => L (Pi.single j 1)
  have h1 : ∀ k : J → ℝ, k ᵥ* Ω₀ = L k := by
    intro k
    have h2 : k = ∑ j, k j • (Pi.single j (1 : ℝ) : J → ℝ) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_rhs => rw [h2, map_sum]
    funext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  refine generically_injective (P := Matrix J d ℝ) (fun Ω => Ω.vecMulLinear ∘ₗ A)
    (fun x Ω _ => ?_) (p₀ := Ω₀) fun x x' hx => ?_
  · refine analyticAt_pi_iff.2 fun i => ?_
    show AnalyticAt ℝ (fun Ω : Matrix J d ℝ => ∑ j, A x j * Ω j i) Ω
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.fun_mul
      (analyticAt_entry analyticAt_id j i)
  · have h2 : A x ᵥ* Ω₀ = A x' ᵥ* Ω₀ := hx
    rw [h1, h1] at h2
    exact (DFunLike.congr_fun hL x).symm.trans (h2.trans (DFunLike.congr_fun hL x'))

section Push

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ}

/-- The coefficient of `ς²` in `a.slope 1 z ς`. -/
private noncomputable def top : Act → ℝ → ℝ
  | .sigmoid, _ => -1
  | .silu, z => -z

/-- The coefficient of `ς` in `a.slope 1 z ς`. -/
private noncomputable def low : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => 1 + z

private theorem slope_eq (a : Act) (z s : ℝ) : a.slope 1 z s = s ^ 2 * top a z + s * low a z := by
  cases a
  · show s * (1 - s) = s ^ 2 * -1 + s * 1
    ring
  · show 1 * s + z * (s * (1 - s)) = s ^ 2 * -z + s * (1 + z)
    ring

private theorem level_eq (a : Act) (z s : ℝ) : a.level z s = s * a.level z 1 := by
  cases a
  · exact (mul_one s).symm
  · show z * s = s * (z * 1)
    ring

private theorem top_ne_zero (a : Act) {z : ℝ} (hz : z ≠ 0) : top a z ≠ 0 := by
  cases a
  · exact neg_ne_zero.2 one_ne_zero
  · exact neg_ne_zero.2 hz

omit [Fintype T] [Fintype J] in
/-- The motion of the gated numbers when only the input moves, for `μ = 1`. -/
private theorem gatedMove_input {θ : K.Wt d} {φ : G.Wt d} (v w : Matrix T d ℝ) (ς : T × J → ℝ)
    (t : T) (j : J) : gatedMove K G a θ φ 1 v ς (w, 0) t j
      = a.slope 1 ((v * G.col φ) t j) (ς (t, j)) * ((w * G.col φ) t j * K.val θ v t j)
        + a.level ((v * G.col φ) t j) (ς (t, j)) * fderiv ℝ (K.val θ) v w t j := by
  rw [gatedMove_apply]
  show a.slope 1 ((v * G.col φ) t j) (ς (t, j))
      * ((w * G.col φ + v * G.dotCol φ 0) t j * K.val θ v t j)
    + 1 * (a.level ((v * G.col φ) t j) (ς (t, j)) * (fderiv ℝ (K.val θ) v w + K.dot θ v 0) t j) = _
  rw [map_zero, map_zero, Matrix.mul_zero, add_zero, add_zero, one_mul]

/-- **(G1) where the columns of the gates span the space of the rows:** at one large number for all
gates their motion is larger than all other motions. -/
theorem exists_push_of_spans (hval : ∃ θ : K.Wt d, ∀ i : T × J, ∃ v, K.val θ v i.1 i.2 ≠ 0)
    (hK : K.Analytic) (hG : G.Spans d) :
    ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ),
      Function.Injective (pushMap K G a (fun _ x => x) θ φ Ω v ς) := by
  classical
  obtain ⟨θ, hθ⟩ := hval
  obtain ⟨φ, hφ⟩ := hG
  set c := G.col φ with hc
  -- an input at which no number `p` vanishes, and no argument of a gate whose column is not zero
  obtain ⟨v, hv⟩ : ∃ v : Matrix T d ℝ, ∀ i : T × J, K.val θ v i.1 i.2 ≠ 0 ∧
      ((∃ l, c l i.2 ≠ 0) → (v * c) i.1 i.2 ≠ 0) := by
    refine Generically.exists_mem (Generically.all fun i => Generically.and ?_ ?_)
    · obtain ⟨v, hv⟩ := hθ i
      exact ⟨fun v => K.val θ v i.1 i.2, fun v hv => analyticAt_entry (hK.val_right θ v hv) i.1 i.2,
        ⟨v, hv⟩, fun _ h => h⟩
    · by_cases hl : ∃ l, c l i.2 ≠ 0
      · obtain ⟨l, hl⟩ := hl
        refine ⟨fun v => (v * c) i.1 i.2, fun v _ => analyticAt_mul_apply
          (fun l => analyticAt_entry analyticAt_id i.1 l) fun _ => analyticAt_const,
            ⟨Matrix.of fun _ => Pi.single l 1, ?_⟩, fun _ h _ => h⟩
        show ((Matrix.of fun _ : T => (Pi.single l 1 : d → ℝ)) * c) i.1 i.2 ≠ 0
        simp only [Matrix.mul_apply, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hl
      · exact Generically.of_forall fun _ h => absurd h hl
  -- the part of the motion with `ς²`, for the row of a token `t`
  let A : T → (d → ℝ) →ₗ[ℝ] (J → ℝ) := fun t =>
    { toFun := fun x j => top a ((v * c) t j) * K.val θ v t j * (x ᵥ* c) j
      map_add' := fun x x' => funext fun j => by
        simp only [add_vecMul, Pi.add_apply]
        ring
      map_smul' := fun r x => funext fun j => by
        simp only [smul_vecMul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hA : ∀ t, Function.Injective (A t) := by
    refine fun t => (injective_iff_map_eq_zero _).2 fun x hx => hφ x (funext fun j => ?_)
    have h1 : top a ((v * c) t j) * K.val θ v t j * (x ᵥ* c) j = 0 := congrFun hx j
    by_cases hl : ∃ l, c l j ≠ 0
    · exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (top_ne_zero a ((hv (t, j)).2 hl))
        (hv (t, j)).1)
    · push Not at hl
      show ∑ l, x l * c l j = 0
      exact Finset.sum_eq_zero fun l _ => by rw [hl l, mul_zero]
  obtain ⟨Ω, hΩ⟩ := (Generically.all fun t => generically_injective_vecMul (hA t)).exists_mem
  -- the motion of the output divided by `ς²`, as a function of `ρ = 1/ς`
  let M : ℝ → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ := fun ρ =>
    { toFun := fun w => (Matrix.of fun t j => top a ((v * c) t j) * K.val θ v t j * (w * c) t j
          + ρ * (low a ((v * c) t j) * ((w * c) t j * K.val θ v t j)
            + a.level ((v * c) t j) 1 * fderiv ℝ (K.val θ) v w t j) : Matrix T J ℝ) * Ω
      map_add' := fun w w' => by
        rw [← Matrix.add_mul]
        congr 1
        funext t j
        simp only [Matrix.of_apply, Matrix.add_apply, map_add, Matrix.add_mul]
        ring
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← Matrix.smul_mul]
        congr 1
        funext t j
        simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, Matrix.smul_mul, smul_eq_mul]
        ring }
  have hM0 : Function.Injective (M 0) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => funext fun t => ?_
    refine (injective_iff_map_eq_zero ((Ω.vecMulLinear) ∘ₗ A t)).1 (hΩ t) (w t) ?_
    have h1 : (M 0 w) t = 0 := congrFun hw t
    refine Eq.trans ?_ h1
    show (fun j => top a ((v * c) t j) * K.val θ v t j * (w t ᵥ* c) j) ᵥ* Ω = (fun j =>
      top a ((v * c) t j) * K.val θ v t j * (w * c) t j + 0 * _) ᵥ* Ω
    congr 1
    funext j
    rw [zero_mul, add_zero]
    rfl
  obtain ⟨ρ, hρ, hMρ⟩ := exists_mem_open_of_generically (generically_injective M (fun w ρ _ =>
    analyticAt_matrix_mul (analyticAt_matrix fun t j => analyticAt_const.fun_add
      (analyticAt_id.fun_mul analyticAt_const)) analyticAt_const) hM0)
        (isOpen_ne : IsOpen {ρ : ℝ | ρ ≠ 0}) ⟨1, one_ne_zero⟩
  refine ⟨θ, φ, Ω, v, fun _ => ρ⁻¹, fun w w' hw => hMρ ?_⟩
  have h1 : ∀ w, pushMap K G a (fun _ x => x) θ φ Ω v (fun _ => ρ⁻¹) w = (ρ⁻¹) ^ 2 • M ρ w := by
    intro w
    show rowsMove (fun x : J → ℝ => x) _ (gatedMove K G a θ φ 1 v (fun _ => ρ⁻¹) (w, 0)) * Ω
      = (ρ⁻¹) ^ 2 • (_ * Ω)
    rw [← Matrix.smul_mul]
    congr 1
    funext t j
    rw [rowsMove_apply, fderiv_fun_id]
    show gatedMove K G a θ φ 1 v (fun _ => ρ⁻¹) (w, 0) t j = (ρ⁻¹) ^ 2 * _
    rw [gatedMove_input, slope_eq, level_eq]
    have h2 : ρ ≠ 0 := hρ
    simp only [Matrix.of_apply]
    rw [← hc]
    field_simp
    ring
  rw [h1, h1] at hw
  exact smul_right_injective _ (pow_ne_zero 2 (inv_ne_zero hρ)) hw

/-- A number at which a gate with the argument `z` stands still: "a SiLU with the argument `z` does
not move at `ς = 1 + 1/z`, nor a sigmoid at `ς = 1`". -/
private noncomputable def rest : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => 1 + z⁻¹

private theorem slope_rest (a : Act) {z : ℝ} (hz : z ≠ 0) : a.slope 1 z (rest a z) = 0 := by
  cases a
  · show (1 : ℝ) * (1 - 1) = 0
    ring
  · show 1 * (1 + z⁻¹) + z * ((1 + z⁻¹) * (1 - (1 + z⁻¹))) = 0
    field_simp
    ring

private theorem level_rest (a : Act) {z : ℝ} (hz : z ≠ 0) (hz1 : z ≠ -1) :
    a.level z (rest a z) ≠ 0 := by
  cases a
  · exact one_ne_zero
  · show z * (1 + z⁻¹) ≠ 0
    rw [mul_add, mul_one, mul_inv_cancel₀ hz]
    exact fun h => hz1 (by linarith)

/-- The derivative of the numbers in the input, as a derivative in weights and input together. -/
private theorem fderiv_val_joint (hK : K.Analytic) (θ : K.Wt d) (v w : Matrix T d ℝ) :
    fderiv ℝ (K.val θ) v w
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v) (0, w) :=
  DFunLike.congr_fun (((hK.val (θ, v) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp
    (f := fun v' : Matrix T d ℝ => (θ, v')) v (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ v))).fderiv w

end Push

section Sees

variable {n : ℕ} {K : Core (Fin n) J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ}

/-- The numbers of a token do not see motions of later rows. -/
private theorem fderiv_val_congr (hK : K.Analytic) (hc : K.Causal) (θ : K.Wt d)
    (v : Matrix (Fin n) d ℝ) {w w' : Matrix (Fin n) d ℝ} {t : Fin n} (h : ∀ s ≤ t, w s = w' s) :
    fderiv ℝ (K.val θ) v w t = fderiv ℝ (K.val θ) v w' t := by
  have h1 : ∀ w : Matrix (Fin n) d ℝ, HasDerivAt (fun ρ : ℝ => K.val θ (v + ρ • w) t)
      (fderiv ℝ (K.val θ) v w t) 0 := by
    intro w
    have h2 : HasDerivAt (fun ρ : ℝ => v + ρ • w) w 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
      rwa [one_smul] at h3
    exact hasDerivAt_pi.1 ((hK.val_right θ v
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
        (by rw [zero_smul, add_zero])) t
  refine (h1 w).unique ((h1 w').congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_))
  refine hc _ _ θ.2 t fun s hs => ?_
  show (v + ρ • w) s ᵥ* θ.1 = (v + ρ • w') s ᵥ* θ.1
  have h2 : (v + ρ • w) s = (v + ρ • w') s := by
    show v s + ρ • w s = v s + ρ • w' s
    rw [h s hs]
  rw [h2]

/-- **(G1) for linear attention:** the gates stand still at some numbers, and the numbers of the
memory see all motions of the input, token by token. -/
theorem exists_push_of_sees (hK : K.Analytic) (hc : K.Causal) (hs : K.Sees d) (hm : RowMap m)
    {φ : G.Wt d} {y : d → ℝ} (hy : ∀ j, (y ᵥ* G.col φ) j ≠ 0) :
    ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (v : Matrix (Fin n) d ℝ) (ς : Fin n × J → ℝ),
      Function.Injective (pushMap K G a m θ φ Ω v ς) := by
  classical
  -- the motions of the numbers of a token when only its own row moves
  let D : Fin n → K.Wt d × Matrix (Fin n) d ℝ → (d → ℝ) →ₗ[ℝ] (J → ℝ) := fun t x =>
    { toFun := fun u => fderiv ℝ (K.val x.1) x.2 (oneRow t u) t
      map_add' := fun u u' => by
        have h1 : oneRow t (u + u') = oneRow t u + oneRow t u' := funext fun s => by
          show (if s = t then u + u' else 0) = (if s = t then u else 0) + if s = t then u' else 0
          split_ifs
          · rfl
          · exact (add_zero _).symm
        rw [h1, map_add]
        rfl
      map_smul' := fun r u => by
        have h1 : oneRow t (r • u) = r • oneRow t u := funext fun s => by
          show (if s = t then r • u else 0) = r • if s = t then u else 0
          split_ifs
          · rfl
          · exact (smul_zero _).symm
        rw [h1, map_smul]
        rfl }
  -- generic weights and inputs at which all of them are injective, and where no argument of a gate
  -- is `0` or `-1`
  have h1 : Generically fun x : K.Wt d × Matrix (Fin n) d ℝ => ∀ t, Function.Injective (D t x) := by
    refine Generically.all fun t => ?_
    obtain ⟨θ, v, h⟩ := hs t
    refine generically_injective (D t) (fun u x _ => ?_) (p₀ := (θ, v)) ?_
    · have h2 : AnalyticAt ℝ (fun x : K.Wt d × Matrix (Fin n) d ℝ =>
          fderiv ℝ (fun x : K.Wt d × Matrix (Fin n) d ℝ => K.val x.1 x.2) x (0, oneRow t u)) x :=
        analyticAt_fderiv_apply (hK.val x (Set.mem_univ _)) analyticAt_id analyticAt_const
      have h3 : (fun x : K.Wt d × Matrix (Fin n) d ℝ => D t x u) = fun x =>
          fderiv ℝ (fun x : K.Wt d × Matrix (Fin n) d ℝ => K.val x.1 x.2) x (0, oneRow t u) t :=
        funext fun x => congrFun (fderiv_val_joint hK x.1 x.2 (oneRow t u)) t
      rw [h3]
      exact analyticAt_pi_iff.1 h2 t
    · refine (injective_iff_map_eq_zero _).2 fun u hu => h u fun j => ?_
      have h2 : HasDerivAt (fun ρ : ℝ => v + ρ • oneRow t u) (oneRow t u) 0 := by
        have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (oneRow t u)).const_add v
        rwa [one_smul] at h3
      have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((hK.val_right θ v
        (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
          (by rw [zero_smul, add_zero])) t) j
      have h4 : fderiv ℝ (K.val θ) v (oneRow t u) t j = 0 := congrFun hu j
      exact h3.congr_deriv h4
  have h2 : ∀ r : ℝ, r = 0 ∨ r = -1 → Generically fun x : K.Wt d × Matrix (Fin n) d ℝ =>
      ∀ i : Fin n × J, (x.2 * G.col φ) i.1 i.2 ≠ r := by
    intro r hr
    refine Generically.all fun i => ⟨fun x => (x.2 * G.col φ) i.1 i.2 - r, fun x _ =>
      (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_snd i.1 l)
        fun _ => analyticAt_const).fun_sub analyticAt_const, ?_, fun x hx => sub_ne_zero.1 hx⟩
    rcases hr with rfl | rfl
    · refine ⟨(0, Matrix.of fun _ => y), ?_⟩
      show (y ᵥ* G.col φ) i.2 - 0 ≠ 0
      rw [sub_zero]
      exact hy i.2
    · refine ⟨(0, 0), ?_⟩
      show ((0 : Matrix (Fin n) d ℝ) * G.col φ) i.1 i.2 - -1 ≠ 0
      rw [Matrix.zero_mul, Matrix.zero_apply]
      norm_num
  obtain ⟨⟨θ, v⟩, hD, hz0, hz1⟩ :=
    (h1.and ((h2 0 (Or.inl rfl)).and (h2 (-1) (Or.inr rfl)))).exists_mem
  let ς : Fin n × J → ℝ := fun i => rest a ((v * G.col φ) i.1 i.2)
  let ℓ : Fin n → J → ℝ := fun t j => a.level ((v * G.col φ) t j) (ς (t, j))
  have hℓ : ∀ t j, ℓ t j ≠ 0 := fun t j => level_rest a (hz0 (t, j)) (hz1 (t, j))
  -- the motion of the row of a token of the output, before the matrix `Ω`
  let A : Fin n → (d → ℝ) →ₗ[ℝ] (J → ℝ) := fun t =>
    (fderiv ℝ (m 1) (gatedVal K G a θ φ v ς t)).toLinearMap ∘ₗ
      { toFun := fun u j => ℓ t j * D t (θ, v) u j
        map_add' := fun u u' => funext fun j => by
          rw [map_add]
          exact mul_add _ _ _
        map_smul' := fun r u => funext fun j => by
          rw [map_smul]
          exact mul_left_comm _ _ _ }
  have hA : ∀ t, Function.Injective (A t) := by
    refine fun t => (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h3 := hm.injective _ (hu.trans (map_zero _).symm)
    refine (injective_iff_map_eq_zero _).1 (hD t) u (funext fun j => ?_)
    exact (mul_eq_zero.1 (congrFun h3 j)).resolve_left (hℓ t j)
  obtain ⟨Ω, hΩ⟩ := (Generically.all fun t => generically_injective_vecMul (hA t)).exists_mem
  refine ⟨θ, φ, Ω, v, ς, (injective_iff_map_eq_zero _).2 fun w hw => ?_⟩
  -- the rows of the input stand still, one after the other
  have h3 : ∀ k : ℕ, ∀ t : Fin n, (t : ℕ) = k → w t = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht
      have h4 : ∀ s ≤ t, w s = oneRow t (w t) s := by
        intro s hs
        rcases hs.lt_or_eq with hs | rfl
        · rw [ih s (by rw [← ht]; exact hs) s rfl]
          exact (ite_eq_right hs.ne).symm
        · exact (ite_eq_left rfl).symm
      have h5 := fderiv_val_congr hK hc θ v h4
      refine (injective_iff_map_eq_zero (Ω.vecMulLinear ∘ₗ A t)).1 (hΩ t) (w t) ?_
      have h6 : (pushMap K G a m θ φ Ω v ς w) t = 0 := congrFun hw t
      refine Eq.trans ?_ h6
      show fderiv ℝ (m 1) (gatedVal K G a θ φ v ς t) (fun j => ℓ t j
          * fderiv ℝ (K.val θ) v (oneRow t (w t)) t j) ᵥ* Ω
        = fderiv ℝ (m 1) (gatedVal K G a θ φ v ς t) (gatedMove K G a θ φ 1 v ς (w, 0) t) ᵥ* Ω
      congr 2
      funext j
      rw [gatedMove_input, slope_rest a (hz0 (t, j)), zero_mul, zero_add, h5]
  exact funext fun t => h3 t t rfl

end Sees

/-! ### All properties together -/

section Exists

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ}

/-- The motion of the output with free numbers is analytic in the weights. -/
private theorem analyticAt_pushMap_weights (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hm : RowMap m) (v w : Matrix T d ℝ) (ς : T × J → ℝ)
    (p : (K.Wt d × G.Wt d) × Matrix J d ℝ) :
    AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      pushMap K G a m p.1.1 p.1.2 p.2 v ς w) p := by
  have h1 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => p.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => G.col p.1.2) p :=
    (Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_snd.comp analyticAt_fst) rfl
  have hz : ∀ (u : Matrix T d ℝ) t j,
      AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => (u * G.col p.1.2) t j) p :=
    fun u t j => analyticAt_mul_apply (fun _ => analyticAt_const) fun l => analyticAt_entry h2 l j
  have hp : ∀ t j, AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => K.val p.1.1 v t j) p :=
    fun t j => analyticAt_entry ((hK.val_left v _ (Set.mem_univ _)).comp_of_eq h1 rfl) t j
  have hF : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      gatedVal K G a p.1.1 p.1.2 v ς) p := analyticAt_matrix fun t j =>
    (a.analyticAt_level (hz v t j) analyticAt_const).fun_mul (hp t j)
  have hF' : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      gatedMove K G a p.1.1 p.1.2 1 v ς (w, 0)) p := by
    refine analyticAt_matrix fun t j => ?_
    simp only [gatedMove_input]
    have h3 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
        fderiv ℝ (K.val p.1.1) v w t j) p := by
      have h4 : (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => fderiv ℝ (K.val p.1.1) v w) = fun p =>
          fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (p.1.1, v) (0, w) :=
        funext fun p => fderiv_val_joint hK p.1.1 v w
      have h5 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
          fderiv ℝ (K.val p.1.1) v w) p := by
        rw [h4]
        exact analyticAt_fderiv_apply (b := fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => (p.1.1, v))
          (hK.val _ (Set.mem_univ _)) (h1.prod analyticAt_const) analyticAt_const
      exact analyticAt_entry h5 t j
    exact ((a.analyticAt_slope analyticAt_const (hz v t j) analyticAt_const).fun_mul
      ((hz w t j).fun_mul (hp t j))).fun_add
        ((a.analyticAt_level (hz v t j) analyticAt_const).fun_mul h3)
  exact analyticAt_matrix_mul (analyticAt_rowsMove
    (μ := fun _ : (K.Wt d × G.Wt d) × Matrix J d ℝ => (1 : ℝ))
      (fun _ => hm.analyticAt _ _ (Or.inl one_ne_zero)) analyticAt_const hF hF') analyticAt_snd

/-- At generic weights the directions along which the columns of the gates do not move form a space
of dimension at most `s₂`, if they do so at some weights. -/
private theorem generically_still_le (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₂ : ℕ} {φ₀ : G.Wt d}
    (h : Module.finrank ℝ (G.still φ₀) ≤ s₂) :
    Generically fun φ : G.Wt d => Module.finrank ℝ (G.still φ) ≤ s₂ := by
  have h1 : ∀ φ : G.Wt d, commonKer (fun _ : Unit => G.dotCol φ) = G.still φ := fun φ =>
    Submodule.ext fun x => mem_commonKer.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  have h2 := generically_finrank_commonKer_le (fun (φ : G.Wt d) (_ : Unit) => G.dotCol φ)
    (fun _ x φ hφ => analyticAt_fderiv_apply (Gate.analyticOnNhd_col hG φ hφ) analyticAt_id
      analyticAt_const) φ₀
  refine h2.mono fun φ hφ => ?_
  rw [h1, h1] at hφ
  exact hφ.trans h

/-- **Good weights exist,** if the core has its properties at generic weights, the gates have no
more than `s₂` symmetries, the layer has at least `d` output channels, and (G1) can be seen at some
weights and numbers. -/
theorem exists_goodWeights [Nonempty d] (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hm : RowMap m) {s₁ s₂ : ℕ} (hcore : Generically fun θ : K.Wt d => GoodCore K m θ s₁)
    (hGr : G.Rigid d s₂) (hJ : Fintype.card d ≤ Fintype.card J)
    (hpush : ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ),
      Function.Injective (pushMap K G a m θ φ Ω v ς)) :
    ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ), GoodWeights K G a m θ φ Ω s₁ s₂ := by
  classical
  obtain ⟨φ₀, hφ₀, y, hy, hyi⟩ := hGr
  obtain ⟨θ₁, φ₁, Ω₁, v₁, ς₁, hpush⟩ := hpush
  obtain ⟨i₀⟩ := ‹Nonempty d›
  -- the generic properties
  have h1 := hcore.comp_linearMap ((ContinuousLinearMap.fst ℝ (K.Wt d) (G.Wt d)).comp
    (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ))) fun x => ⟨((x, 0), 0), rfl⟩
  have h2 := (generically_still_le hG hφ₀).comp_linearMap
    ((ContinuousLinearMap.snd ℝ (K.Wt d) (G.Wt d)).comp
      (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ))) fun x => ⟨((0, x), 0), rfl⟩
  have h3 := ((generically_rank_eq_card hJ).and (generically_ne_zero (J := J) i₀)).comp_linearMap
    (ContinuousLinearMap.snd ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)) fun x => ⟨(0, x), rfl⟩
  have h4 := generically_injective (P := (K.Wt d × G.Wt d) × Matrix J d ℝ)
    (fun p => pushMap K G a m p.1.1 p.1.2 p.2 v₁ ς₁)
    (fun w p _ => analyticAt_pushMap_weights hK hG hm v₁ w ς₁ p) (p₀ := ((θ₁, φ₁), Ω₁)) hpush
  -- together with the rates of the gates
  obtain ⟨⟨⟨θ, φ⟩, Ω⟩, ⟨⟨hθ, hφ⟩, ⟨hr, hΩ⟩, hinj⟩, hpos, hind⟩ :=
    exists_rates_and (P := (K.Wt d × G.Wt d) × Matrix J d ℝ) (c := fun p => y ᵥ* G.col p.1.2)
      (fun j p _ => (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul
        (analyticAt_entry ((Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq
          (f := fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => p.1.2)
            (analyticAt_snd.comp analyticAt_fst) rfl) l j)))
      (p₀ := ((0, φ₀), 0)) hy hyi ((h1.and h2).and (h3.and h4))
  refine ⟨θ, φ, Ω, hθ.pairs, hφ, hθ.value, hθ.varies, hθ.passes, ⟨y, hpos, hind⟩, ?_,
    fun j h => hΩ j (congrFun h i₀), v₁, ς₁, hinj⟩
  -- a matrix with independent columns has a left inverse
  have h5 : LinearIndependent ℝ Ω.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, ← hr]
    exact Matrix.rank_eq_finrank_span_cols Ω
  intro k
  obtain ⟨Ω', hΩ'⟩ := (Matrix.mulVecLin Ω).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 h5))
  refine ⟨k ᵥ* LinearMap.toMatrix' Ω', ?_⟩
  have h6 : LinearMap.toMatrix' Ω' * Ω = 1 := by
    have h7 := congrArg LinearMap.toMatrix' hΩ'
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at h7
  show (k ᵥ* LinearMap.toMatrix' Ω') ᵥ* Ω = k
  rw [vecMul_vecMul, h6, vecMul_one]

end Exists

end LinearHybrid
