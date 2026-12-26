import LinearHybrid.Layers.GatedStep

/-!
# Layers with output gates in networks without skips

Paper, Appendix B.6, proof of Theorem 4: "weights that are good at `k+1` can be completed to good
weights at `k`", for a new layer.

* `GatedForm`: a layer whose output at large weights of the gates is `M(F) Ω`, with the gated
  numbers `F` at the true numbers `σ(λ z)` of the gates.
* `GatedForm.chained`: **the step of the induction,** from good weights.
* `gatedForm_gated`, `gatedForm_gatedNorm`: the two kinds of layers, `f_t = g_t ⊙ p_t` and
  `f_t = γ ⊙ N(g_t ⊙ o_t)`.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- **The true numbers of the gates,** `σ(λ z)`, for the arguments `z = v c` at the weights `φ`. -/
noncomputable def trueNumbers (G : Gate J) (lam : ℝ) (φ : G.Wt d) (v : Matrix T d ℝ) : T × J → ℝ :=
  fun i => Real.sigmoid (lam * (v * G.col φ) i.1 i.2)

/-- **A layer whose output is `M(F) Ω`** at the weights `wt λ θ φ Ω`, and whose output moves as in
equation (14) when its weights move along `η` and its input by `w`. The unknowns of equation (14)
are linear functions `dir λ Ω η` of the direction, up to a space of directions of dimension at most
`extra`. -/
structure GatedForm (s : LayerSpec T d) (K : Core T J) (G : Gate J) (a : Act)
    (m : ℝ → (J → ℝ) → J → ℝ) (extra : ℕ) where
  wt : ℝ → K.Wt d → G.Wt d → Matrix J d ℝ → s.Wt
  dir : ℝ → Matrix J d ℝ → s.Wt →ₗ[ℝ] (K.Wt d × G.Wt d) × Matrix J d ℝ
  finrank_ker : ∀ lam Ω, 0 < lam → Module.finrank ℝ (LinearMap.ker (dir lam Ω)) ≤ extra
  out_eq : ∀ lam θ φ Ω v, 0 < lam → s.out (wt lam θ φ Ω) v
    = onRows (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v)) * Ω
  move_eq : ∀ lam θ φ Ω v w η, 0 < lam →
    fderiv ℝ (fun q' => s.out q' v) (wt lam θ φ Ω) η + fderiv ℝ (s.out (wt lam θ φ Ω)) v w
      = lam • (rowsMove (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v))
            (gatedMove K G a θ φ lam⁻¹ v (trueNumbers G lam φ v) (w, (dir lam Ω η).1)) * Ω
          + lam⁻¹ • (onRows (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v))
              * (dir lam Ω η).2))

namespace GatedForm

variable {s : LayerSpec T d} {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ}
  {extra : ℕ}

/-- A space that a linear map takes into `S` has at most the dimension of `S` plus that of the
kernel. -/
private theorem finrank_le_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (Λ : V →ₗ[ℝ] W)
    {P : Submodule ℝ V} {S : Submodule ℝ W} (h : ∀ x ∈ P, Λ x ∈ S) {n : ℕ}
    (hn : Module.finrank ℝ (LinearMap.ker Λ) ≤ n) :
    Module.finrank ℝ P ≤ Module.finrank ℝ S + n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Λ.domRestrict P)
  have h2 : Module.finrank ℝ (LinearMap.range (Λ.domRestrict P)) ≤ Module.finrank ℝ S := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    exact h x.1 x.2
  have h3 : Module.finrank ℝ (LinearMap.ker (Λ.domRestrict P))
      ≤ Module.finrank ℝ (LinearMap.ker Λ) := by
    let g : LinearMap.ker (Λ.domRestrict P) →ₗ[ℝ] LinearMap.ker Λ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy => ?_
    have h4 : (g x : V) = g y := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h4)
  omega

/-- The point `(1/λ, h, σ(λ z))` at which the maps of free numbers are those of the layer. -/
private noncomputable def pt (G : Gate J) (χ : Normalization) (lam : ℝ) (φ : G.Wt d)
    (h : Matrix T d ℝ) : ℝ × Matrix T d ℝ × (T × J → ℝ) :=
  (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2))

/-- The derivative of the network from the hidden state before the layer on. -/
private theorem fderiv_before (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest T d} (hr : r.Analytic) (q : s.Wt) (h w : Matrix T d ℝ) :
    fderiv ℝ (r.before s χ q).B h w = fderiv ℝ r.B (s.out q (χ.map h))
      (fderiv ℝ (s.out q) (χ.map h) (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w)) := by
  have h1 : HasFDerivAt (χ.map : Matrix T d ℝ → Matrix T d ℝ) (fderiv ℝ χ.map h) h :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (s.out q) (fderiv ℝ (s.out q) (χ.map h)) (χ.map h) := by
    have h3 : AnalyticAt ℝ (s.out q) (χ.map h) :=
      (hs (q, χ.map h) (Set.mem_univ _)).comp_of_eq (f := fun v : Matrix T d ℝ => (q, v))
        (analyticAt_const.prod analyticAt_id) rfl
    exact h3.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt r.B (fderiv ℝ r.B (s.out q (χ.map h))) (s.out q (χ.map h)) :=
    (hr.output _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h4 := h3.comp h (h2.comp h h1)
  exact DFunLike.congr_fun h4.fderiv w

/-- The left side of equation (13) for the network from the hidden state before the layer on, at
large weights. -/
private theorem before_eq (F : GatedForm s K G a m extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest T d} (hr : r.Analytic) {lam : ℝ} (hlam : 0 < lam) (θ : K.Wt d) (φ : G.Wt d)
    (Ω : Matrix J d ℝ) (h : Matrix T d ℝ)
    (w : Matrix T d ℝ) (η : s.Wt) (u : r.U) :
    fderiv ℝ (r.before s χ (F.wt lam θ φ Ω)).B h w
        + (r.before s χ (F.wt lam θ φ Ω)).R h (η, u)
      = lam • stepMap K G a m χ θ φ Ω r (pt G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u) := by
  have h1 : (r.before s χ (F.wt lam θ φ Ω)).R h (η, u)
      = fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (s.out (F.wt lam θ φ Ω) (χ.map h)) u := rfl
  have h2 := F.move_eq lam θ φ Ω (χ.map h)
    (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w) η hlam
  have h3 : lam • stepMap K G a m χ θ φ Ω r (pt G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u)
      = lam • (fderiv ℝ r.B (onRows (m lam⁻¹)
            (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω)
          (rowsMove (m lam⁻¹) (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
              (gatedMove K G a θ φ lam⁻¹ (χ.map h) (trueNumbers G lam φ (χ.map h))
                (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, (F.dir lam Ω η).1)) * Ω
            + lam⁻¹ • (onRows (m lam⁻¹)
                (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
                  * (F.dir lam Ω η).2))
        + lam⁻¹ • r.R (onRows (m lam⁻¹)
            (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω) u) := rfl
  have h4 : (fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
        (fderiv ℝ (s.out (F.wt lam θ φ Ω)) (χ.map h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w))
      + (fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (s.out (F.wt lam θ φ Ω) (χ.map h)) u) : r.Y)
      = lam • stepMap K G a m χ θ φ Ω r (pt G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u) := by
    rw [← add_assoc, ← map_add, add_comm (fderiv ℝ (s.out _) _ _), h2, h3,
      ← F.out_eq lam θ φ Ω (χ.map h) hlam, map_smul, smul_add, smul_smul lam lam⁻¹,
      mul_inv_cancel₀ hlam.ne', one_smul]
  exact (congrArg₂ (fun x y : r.Y => x + y) (fderiv_before hs hχ hr _ h w) h1).trans h4

/-- **The step of the induction for a new layer:** from good weights with free numbers to good
weights with the true numbers, at large weights of the gates. -/
theorem chained [Nonempty T] [Nonempty J] (F : GatedForm s K G a m extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hm : RowMap m) {s₁ s₂ : ℕ}
    (hgood : ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ), GoodWeights K G a m θ φ Ω s₁ s₂) :
    Chained s (s₁ + s₂ + extra) := by
  classical
  intro χ hχ r hr hreg
  obtain ⟨θ, φ, Ω, hg⟩ := hgood
  obtain ⟨y, hy, hyi⟩ := hg.rates
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ := exists_nhd_of_gates (T := T) hχ hy
    (f := fun (i : T × J) v => K.val θ v i.1 i.2)
    (fun i v hv => analyticAt_entry (hK.val_right θ v hv) i.1 i.2) hg.value
  have h𝒱 : IsPreconnected {ς : T × J → ℝ | ∀ i, 0 < ς i} := Convex.isPreconnected
    fun _ hx _ hy _ _ ha hb hab i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab
  -- the gated numbers do not vanish
  have hnum : ∀ p ∈ (Set.univ ×ˢ 𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} :
      Set (ℝ × Matrix T d ℝ × (T × J → ℝ))), ∀ t j, stepNum K G a χ θ φ p t j ≠ 0 := by
    rintro ⟨μ, h, ς⟩ ⟨_, hh, hς⟩ t j
    exact mul_ne_zero (a.level_ne_zero (hz h hh t j).ne' (hς (t, j)).ne') (hp h hh (t, j))
  -- both statements hold for all large `λ`
  have h1 := eventually_finrank_le_of_gates hχ hyi h𝒳 h𝒳c hne hz h𝒱 (fun _ => one_pos)
    (𝒯 := countMap K G a m χ θ φ Ω r) fun x p hp =>
      analyticAt_countMap hχ hK hm hr (Or.inr (hnum p hp)) x
  have h2 := eventually_exists_injective_of_gates hχ hyi h𝒳 h𝒳c hz h𝒱 (fun _ => one_pos)
    (𝒯 := regularMap K G a m χ θ φ Ω r) (fun x p hp =>
      analyticAt_regularMap hχ hK hm hr (Or.inr (hnum p hp)) x)
        (hg.exists_injective hχ hK hm hr hreg h𝒳 hne hz hp)
  obtain ⟨lam, ⟨hle, h₁, -, hinj⟩, hlam⟩ := ((h1.and h2).and (eventually_gt_atTop 0)).exists
  refine ⟨F.wt lam θ φ Ω, ⟨h₁, fun w w' hw => ?_⟩, ?_⟩
  · -- (G1)
    have h3 : ∀ w, fderiv ℝ (r.before s χ (F.wt lam θ φ Ω)).B h₁ w
        = lam • regularMap K G a m χ θ φ Ω r (pt G χ lam φ h₁) w := by
      intro w
      have h4 := F.before_eq hs hχ hr hlam θ φ Ω h₁ w 0 0
      have h5 : (r.before s χ (F.wt lam θ φ Ω)).R h₁ ((0, 0) : s.Wt × r.U) = 0 := map_zero _
      rw [h5, map_zero (F.dir lam Ω)] at h4
      exact (add_zero _).symm.trans h4
    rw [h3, h3] at hw
    exact hinj (smul_right_injective _ hlam.ne' hw)
  · -- (G2)
    set S : Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :=
      ⨅ h : 𝒳, LinearMap.ker (countMap K G a m χ θ φ Ω r (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map (h : Matrix T d ℝ) * G.col φ) i.1 i.2))) with hS
    let Λ : (Matrix d d ℝ × s.Wt × r.U) →ₗ[ℝ]
        Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
      LinearMap.id.prodMap ((F.dir lam Ω).prodMap LinearMap.id)
    -- a pair of equation (13) for the network solves the equation with the true numbers
    have h3 : ∀ x : Matrix d d ℝ × s.Wt × r.U, x ∈ (r.before s χ (F.wt lam θ φ Ω)).pairs →
        Λ x ∈ S := by
      rintro ⟨Z, η, u⟩ hx
      refine (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_
      have h4 := F.before_eq hs hχ hr hlam θ φ Ω h ((h : Matrix T d ℝ) * Z) η u
      exact (smul_eq_zero.1 (h4.symm.trans (hx h))).resolve_left hlam.ne'
    have h4 : Module.finrank ℝ (LinearMap.ker Λ) ≤ extra := by
      let g : LinearMap.ker Λ →ₗ[ℝ] LinearMap.ker (F.dir lam Ω) :=
        { toFun := fun x => ⟨x.1.2.1, by
            have e1 : Λ x.1 = 0 := LinearMap.mem_ker.1 x.2
            have e2 : (Λ x.1).2.1 = 0 := by rw [e1]; rfl
            exact e2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (LinearMap.finrank_le_finrank_of_injective (f := g) fun x x' hx => ?_).trans
        (F.finrank_ker lam Ω hlam)
      have e1 : x.1.2.1 = x'.1.2.1 := congrArg Subtype.val hx
      have e2 : Λ x.1 = Λ x'.1 := (LinearMap.mem_ker.1 x.2).trans (LinearMap.mem_ker.1 x'.2).symm
      have e4 : (Λ x.1).1 = (Λ x'.1).1 := by rw [e2]
      have e5 : (Λ x.1).2.2 = (Λ x'.1).2.2 := by rw [e2]
      exact Subtype.ext (Prod.ext e4 (Prod.ext e1 e5))
    have h5 : Module.finrank ℝ (r.before s χ (F.wt lam θ φ Ω)).pairs
        ≤ Module.finrank ℝ S + extra := finrank_le_of_map Λ h3 h4
    have h6 := hle.trans (hg.count hχ hK hG hm hr hreg h𝒳 hne hz hp)
    omega

end GatedForm

/-! ### The motion of the gated numbers at large weights -/

section Motion

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ}

/-- The numbers of a core when its weights and its input move together. -/
theorem Core.Analytic.hasDerivAt_both (hK : K.Analytic) (θ θ' : K.Wt d) (v w : Matrix T d ℝ) (t : T)
    (j : J) : HasDerivAt (fun ρ : ℝ => K.val (θ + ρ • θ') (v + ρ • w) t j)
      ((fderiv ℝ (K.val θ) v w + K.dot θ v θ') t j) 0 := by
  have h0 := (hK.val (θ, v) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h1 : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (x y : P),
      HasDerivAt (fun ρ : ℝ => x + ρ • y) y 0 := by
    intro P _ _ x y
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    rwa [one_smul] at h2
  have h2 := h0.comp_hasDerivAt_of_eq (0 : ℝ) ((h1 θ θ').prodMk (h1 v w))
    (by rw [zero_smul, add_zero, zero_smul, add_zero])
  have e1 : K.dot θ v θ'
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v) (θ', 0) :=
    DFunLike.congr_fun (h0.comp (f := fun θ' : K.Wt d => (θ', v)) θ
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ v)).fderiv θ'
  have e2 : fderiv ℝ (K.val θ) v w
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v) (0, w) :=
    DFunLike.congr_fun (h0.comp (f := fun v' : Matrix T d ℝ => (θ, v')) v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ v)).fderiv w
  rw [e1, e2, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) j

/-- The gated numbers, times `a.unit (1/λ)`, along a line of weights and inputs. The matrix that
acts on the input in the gates has the size `λ`. -/
noncomputable def lineNumber (K : Core T J) (G : Gate J) (a : Act) (lam : ℝ) (θ θ' : K.Wt d)
    (φ φ' : G.Wt d) (v w : Matrix T d ℝ) (t : T) (ρ : ℝ) : J → ℝ := fun j =>
  a.unit lam⁻¹ * (a.fn (((v + ρ • w) * G.col (G.grow lam φ + ρ • φ')) t j)
    * K.val (θ + ρ • θ') (v + ρ • w) t j)

/-- The direction `φ'` of the gates in the units of the weights `φ`. -/
noncomputable def shrink (G : Gate J) (lam : ℝ) (φ' : G.Wt d) : G.Wt d := (lam⁻¹ • φ'.1, φ'.2)

omit [Fintype T] [Fintype J] in
/-- At the start of the line these are the gated numbers at the true numbers of the gates. -/
theorem lineNumber_zero {lam : ℝ} (hlam : 0 < lam) (θ θ' : K.Wt d) (φ φ' : G.Wt d)
    (v w : Matrix T d ℝ) (t : T) :
    lineNumber K G a lam θ θ' φ φ' v w t 0 = gatedVal K G a θ φ v (trueNumbers G lam φ v) t := by
  funext j
  have h1 := a.unit_mul_fn (inv_ne_zero hlam.ne') ((v * G.col φ) t j)
  rw [inv_inv] at h1
  have h2 : (v * G.col (G.grow lam φ)) t j = lam * (v * G.col φ) t j := by
    rw [Gate.col_grow, Matrix.mul_smul]
    rfl
  show a.unit lam⁻¹ * (a.fn (((v + (0 : ℝ) • w) * G.col (G.grow lam φ + (0 : ℝ) • φ')) t j)
    * K.val (θ + (0 : ℝ) • θ') (v + (0 : ℝ) • w) t j) = _
  simp only [zero_smul, add_zero]
  rw [h2, ← mul_assoc, h1]
  rfl

/-- **The motion of the gated numbers at large weights** is `λ` times `gatedMove`. -/
theorem hasDerivAt_lineNumber (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) {lam : ℝ}
    (hlam : 0 < lam) (θ θ' : K.Wt d) (φ φ' : G.Wt d) (v w : Matrix T d ℝ) (t : T) (j : J) :
    HasDerivAt (fun ρ => lineNumber K G a lam θ θ' φ φ' v w t ρ j)
      (lam * gatedMove K G a θ φ lam⁻¹ v (trueNumbers G lam φ v) (w, (θ', shrink G lam φ')) t j)
        0 := by
  -- the columns of the gates
  have h1 : ∀ i, HasDerivAt (fun ρ : ℝ => G.col (G.grow lam φ + ρ • φ') i j)
      ((lam • G.dotCol φ (shrink G lam φ')) i j) 0 := by
    intro i
    have h2 := Gate.hasDerivAt_col_grow hG hlam.ne' φ (lam • shrink G lam φ') i j
    have h3 : G.growDir lam (lam • shrink G lam φ') = φ' := by
      refine Prod.ext ?_ ?_
      · show lam • lam⁻¹ • φ'.1 = φ'.1
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      · show lam⁻¹ • lam • φ'.2 = φ'.2
        rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [h3, map_smul] at h2
    exact h2
  -- the arguments of the gates
  have h2 : ∀ l, HasDerivAt (fun ρ : ℝ => (v + ρ • w) t l) (w t l) 0 := by
    intro l
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w t l)).const_add (v t l)
  have h3 := hasDerivAt_mul_apply (f := fun ρ : ℝ => v + ρ • w) (f' := w) (i := t) (j := j) h2 h1
  simp only [zero_smul, add_zero] at h3
  have h4 : (w * G.col (G.grow lam φ) + v * lam • G.dotCol φ (shrink G lam φ')) t j
      = lam * (w * G.col φ + v * G.dotCol φ (shrink G lam φ')) t j := by
    rw [Gate.col_grow, Matrix.mul_smul, Matrix.mul_smul, ← smul_add]
    rfl
  rw [h4] at h3
  have hz : (v * G.col (G.grow lam φ)) t j = lam * (v * G.col φ) t j := by
    rw [Gate.col_grow, Matrix.mul_smul]
    rfl
  -- the product with the numbers of the core
  have h5 := ((a.hasDerivAt ((v * G.col (G.grow lam φ)) t j)).comp_of_eq (0 : ℝ) h3
    (by simp only [zero_smul, add_zero])).fun_mul (hK.hasDerivAt_both θ θ' v w t j)
  refine (h5.const_mul (a.unit lam⁻¹)).congr_deriv ?_
  have h6 := a.unit_mul_slope (inv_ne_zero hlam.ne') ((v * G.col φ) t j)
    (Real.sigmoid (lam * (v * G.col φ) t j))
  have h7 := a.unit_mul_fn (inv_ne_zero hlam.ne') ((v * G.col φ) t j)
  rw [inv_inv] at h6 h7
  simp only [Function.comp_apply, zero_smul, add_zero, hz]
  rw [gatedMove_apply]
  show _ = lam * (a.slope lam⁻¹ ((v * G.col φ) t j) (Real.sigmoid (lam * (v * G.col φ) t j)) * _
    + lam⁻¹ * (a.level ((v * G.col φ) t j) (Real.sigmoid (lam * (v * G.col φ) t j)) * _))
  rw [← h6, ← h7]
  have h8 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  linear_combination (-(a.unit lam⁻¹ * a.fn (lam * (v * G.col φ) t j)
    * (fderiv ℝ (K.val θ) v w + K.dot θ v θ') t j)) * h8

/-- **The motion of the output of a layer at large weights,** `∑_j m(F)_j c_j` with the gated
numbers `F` and numbers `c_j` that move as well. -/
theorem hasDerivAt_lineSum (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) (hm : RowMap m)
    {lam : ℝ} (hlam : 0 < lam) (θ θ' : K.Wt d) (φ φ' : G.Wt d) (v w : Matrix T d ℝ) (t : T)
    {c : ℝ → J → ℝ} {c' : J → ℝ} (hc : ∀ j, HasDerivAt (fun ρ => c ρ j) (c' j) 0) :
    HasDerivAt (fun ρ => ∑ j, m lam⁻¹ (lineNumber K G a lam θ θ' φ φ' v w t ρ) j * c ρ j)
      (∑ j, (lam * rowsMove (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v))
            (gatedMove K G a θ φ lam⁻¹ v (trueNumbers G lam φ v) (w, (θ', shrink G lam φ'))) t j
              * c 0 j
          + onRows (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v)) t j * c' j)) 0 := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (lineNumber K G a lam θ θ' φ φ' v w t)
      (lam • gatedMove K G a θ φ lam⁻¹ v (trueNumbers G lam φ v) (w, (θ', shrink G lam φ')) t) 0 :=
    hasDerivAt_pi.2 fun l => hasDerivAt_lineNumber hK hG hlam θ θ' φ φ' v w t l
  have h2 : DifferentiableAt ℝ (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v) t) := by
    have h3 : AnalyticAt ℝ (m lam⁻¹) (gatedVal K G a θ φ v (trueNumbers G lam φ v) t) :=
      (hm.analyticAt lam⁻¹ _ (Or.inl (inv_ne_zero hlam.ne'))).comp_of_eq
        (f := fun x : J → ℝ => (lam⁻¹, x)) (analyticAt_const.prod analyticAt_id) rfl
    exact h3.differentiableAt
  have h3 := h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
    (lineNumber_zero hlam θ θ' φ φ' v w t).symm
  have h4 := (hasDerivAt_pi.1 h3 j).fun_mul (hc j)
  refine h4.congr_deriv ?_
  rw [map_smul]
  show lam * _ * c 0 j + m lam⁻¹ (lineNumber K G a lam θ θ' φ φ' v w t 0) j * c' j = _
  rw [lineNumber_zero hlam]
  rfl

/-! ### The two kinds of layers -/

/-- **A layer with `f_t = g_t ⊙ p_t`** has the gated form, with the identity in the place of `M`.
The matrix `W_O` is `a.unit (1/λ)` times `Ω`. -/
noncomputable def gatedForm_gated (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) :
    GatedForm (gated (d := d) K G a) K G a (fun _ x => x) 0 where
  wt lam θ φ Ω := ((θ, G.grow lam φ), a.unit lam⁻¹ • Ω)
  dir lam _ :=
    { toFun := fun η => ((η.1.1, shrink G lam η.1.2), (a.unit lam⁻¹)⁻¹ • η.2)
      map_add' := fun η η' => Prod.ext (Prod.ext rfl (Prod.ext (smul_add _ _ _) rfl))
        (smul_add _ _ _)
      map_smul' := fun c η => Prod.ext (Prod.ext rfl (Prod.ext (Matrix.ext fun i j => by
          show lam⁻¹ * (c * η.1.2.1 i j) = c * (lam⁻¹ * η.1.2.1 i j)
          ring) rfl)) (Matrix.ext fun j i => by
        show (a.unit lam⁻¹)⁻¹ * (c * η.2 j i) = c * ((a.unit lam⁻¹)⁻¹ * η.2 j i)
        ring) }
  finrank_ker lam _ hlam := by
    have hu := a.unit_pos (inv_pos.2 hlam)
    rw [LinearMap.ker_eq_bot'.2 fun η hη => ?_, finrank_bot]
    have e1 : η.1.1 = 0 := congrArg (fun z => z.1.1) hη
    have e2 : lam⁻¹ • η.1.2.1 = 0 := congrArg (fun z => z.1.2.1) hη
    have e3 : η.1.2.2 = 0 := congrArg (fun z => z.1.2.2) hη
    have e4 : (a.unit lam⁻¹)⁻¹ • η.2 = 0 := congrArg (fun z => z.2) hη
    exact Prod.ext (Prod.ext e1
      (Prod.ext ((smul_eq_zero.1 e2).resolve_left (inv_ne_zero hlam.ne')) e3))
        ((smul_eq_zero.1 e4).resolve_left (inv_ne_zero hu.ne'))
  out_eq lam θ φ Ω v hlam := by
    refine Matrix.ext fun t i => ?_
    have h1 := lineNumber_zero (a := a) hlam θ (0 : K.Wt d) φ (0 : G.Wt d) v 0 t
    show ∑ j, a.fn ((v * G.col (G.grow lam φ)) t j) * K.val θ v t j * (a.unit lam⁻¹ * Ω j i)
      = ∑ j, gatedVal K G a θ φ v (trueNumbers G lam φ v) t j * Ω j i
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = a.unit lam⁻¹ * (a.fn (((v + (0 : ℝ) • (0 : Matrix T d ℝ))
      * G.col (G.grow lam φ + (0 : ℝ) • (0 : G.Wt d))) t j)
        * K.val (θ + (0 : ℝ) • (0 : K.Wt d)) (v + (0 : ℝ) • (0 : Matrix T d ℝ)) t j) * Ω j i
    simp only [smul_zero, add_zero]
    ring
  move_eq lam θ φ Ω v w η hlam := by
    refine Matrix.ext fun t i => ?_
    have hu := a.unit_pos (inv_pos.2 hlam)
    have h1 := hasDerivAt_out_both (gated_analytic (a := a) hK hG)
      ((θ, G.grow lam φ), a.unit lam⁻¹ • Ω) η v w t i
    have h2 := hasDerivAt_lineSum (a := a) hK hG rowMap_id hlam θ η.1.1 φ η.1.2 v w t
      (c := fun ρ j => Ω j i + ρ * ((a.unit lam⁻¹)⁻¹ * η.2 j i))
      (c' := fun j => (a.unit lam⁻¹)⁻¹ * η.2 j i) fun j => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((a.unit lam⁻¹)⁻¹ * η.2 j i)).const_add (Ω j i)
    refine (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_))).trans ?_
    · show ∑ j, a.fn (((v + ρ • w) * G.col (G.grow lam φ + ρ • η.1.2)) t j)
          * K.val (θ + ρ • η.1.1) (v + ρ • w) t j * (a.unit lam⁻¹ * Ω j i + ρ * η.2 j i)
        = ∑ j, a.unit lam⁻¹ * (a.fn (((v + ρ • w) * G.col (G.grow lam φ + ρ • η.1.2)) t j)
          * K.val (θ + ρ • η.1.1) (v + ρ • w) t j) * (Ω j i + ρ * ((a.unit lam⁻¹)⁻¹ * η.2 j i))
      refine Finset.sum_congr rfl fun j _ => ?_
      generalize a.unit lam⁻¹ = u at hu ⊢
      field_simp
    · simp only [zero_mul, add_zero, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        smul_eq_mul]
      rw [Finset.sum_add_distrib, mul_add, ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam.ne', one_mul,
        Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _) rfl

/-- An RMSNorm on groups of a row that is multiplied by a positive number `u`: the same row, with
the constants multiplied by `u²`. -/
theorem rmsGroups_smul {B : Type} [DecidableEq B] (grp : J → B) (ε : B → ℝ) {u : ℝ} (hu : 0 < u)
    (x : J → ℝ) : rmsGroups grp (fun b => ε b * u ^ 2) (fun l => u * x l) = rmsGroups grp ε x := by
  funext j
  have h1 : (∑ l with grp l = grp j, (u * x l) ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * u ^ 2
      = u ^ 2 * ((∑ l with grp l = grp j, x l ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)) := by
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  show (Real.sqrt _)⁻¹ * (u * x j) = (Real.sqrt _)⁻¹ * x j
  rw [h1, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, mul_inv]
  field_simp

/-- **A layer with `f_t = γ ⊙ N(g_t ⊙ o_t)`** has the gated form, with the normalization in the
place of `M`. All gains are `1`, and `Ω` is `W_O`. A motion of a gain and one of the row of `W_O`
that belongs to it can cancel, so equation (14) does not see one direction for every channel. -/
noncomputable def gatedForm_gatedNorm {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) (hε : ∀ b, 0 < ε b)
    (hs : AnalyticOnNhd ℝ (fun x : (gatedNorm (d := d) K G a grp ε).Wt × Matrix T d ℝ =>
      (gatedNorm K G a grp ε).out x.1 x.2) Set.univ) :
    GatedForm (gatedNorm (d := d) K G a grp ε) K G a
      (fun μ => rmsGroups grp fun b => ε b * a.unit μ ^ 2) (Fintype.card J) where
  wt lam θ φ Ω := (((θ, G.grow lam φ), fun _ => 1), Ω)
  dir lam Ω :=
    { toFun := fun η => ((η.1.1.1, shrink G lam η.1.1.2),
        Matrix.of fun j i => η.1.2 j * Ω j i + η.2 j i)
      map_add' := fun η η' => Prod.ext (Prod.ext rfl (Prod.ext (smul_add _ _ _) rfl))
        (Matrix.ext fun j i => by
          show (η.1.2 j + η'.1.2 j) * Ω j i + (η.2 j i + η'.2 j i)
            = (η.1.2 j * Ω j i + η.2 j i) + (η'.1.2 j * Ω j i + η'.2 j i)
          ring)
      map_smul' := fun c η => Prod.ext (Prod.ext rfl (Prod.ext (Matrix.ext fun i j => by
          show lam⁻¹ * (c * η.1.1.2.1 i j) = c * (lam⁻¹ * η.1.1.2.1 i j)
          ring) rfl)) (Matrix.ext fun j i => by
        show c * η.1.2 j * Ω j i + c * η.2 j i = c * (η.1.2 j * Ω j i + η.2 j i)
        ring) }
  finrank_ker lam Ω hlam := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ (η := J)]
    -- a direction in the kernel is given by the motions of the gains
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.snd ℝ (K.Wt d × G.Wt d) (J → ℝ) ∘ₗ LinearMap.fst ℝ _ (Matrix J d ℝ)) ∘ₗ
        Submodule.subtype _) ?_
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun η hη => ?_)
    have h0 := LinearMap.mem_ker.1 η.2
    have e1 : η.1.1.1.1 = 0 := congrArg (fun z => z.1.1) h0
    have e2 : lam⁻¹ • η.1.1.1.2.1 = 0 := congrArg (fun z => z.1.2.1) h0
    have e3 : η.1.1.1.2.2 = 0 := congrArg (fun z => z.1.2.2) h0
    have e4 : η.1.1.2 = 0 := hη
    have e5 : η.1.2 = 0 := Matrix.ext fun j i => by
      have h1 : η.1.1.2 j * Ω j i + η.1.2 j i = 0 :=
        congrFun (congrFun (congrArg (fun z => z.2) h0) j) i
      have h2 : η.1.1.2 j = 0 := congrFun e4 j
      rw [h2, zero_mul, zero_add] at h1
      exact h1
    exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext e1
      (Prod.ext ((smul_eq_zero.1 e2).resolve_left (inv_ne_zero hlam.ne')) e3)) e4) e5)
  out_eq lam θ φ Ω v hlam := by
    refine Matrix.ext fun t i => ?_
    have hu := a.unit_pos (inv_pos.2 hlam)
    have h1 := lineNumber_zero (a := a) hlam θ (0 : K.Wt d) φ (0 : G.Wt d) v 0 t
    have h2 : lineNumber K G a lam θ (0 : K.Wt d) φ (0 : G.Wt d) v 0 t 0
        = fun l => a.unit lam⁻¹ * (a.fn ((v * G.col (G.grow lam φ)) t l) * K.val θ v t l) := by
      funext l
      show a.unit lam⁻¹ * (a.fn (((v + (0 : ℝ) • (0 : Matrix T d ℝ))
        * G.col (G.grow lam φ + (0 : ℝ) • (0 : G.Wt d))) t l)
          * K.val (θ + (0 : ℝ) • (0 : K.Wt d)) (v + (0 : ℝ) • (0 : Matrix T d ℝ)) t l) = _
      simp only [smul_zero, add_zero]
    show ∑ j, 1 * rmsGroups grp ε (fun l => a.fn ((v * G.col (G.grow lam φ)) t l) * K.val θ v t l) j
        * Ω j i
      = ∑ j, rmsGroups grp (fun b => ε b * a.unit lam⁻¹ ^ 2)
          (gatedVal K G a θ φ v (trueNumbers G lam φ v) t) j * Ω j i
    rw [← h1, h2, rmsGroups_smul grp ε hu]
    exact Finset.sum_congr rfl fun j _ => by rw [one_mul]
  move_eq lam θ φ Ω v w η hlam := by
    refine Matrix.ext fun t i => ?_
    have hu := a.unit_pos (inv_pos.2 hlam)
    have h1 := hasDerivAt_out_both hs (((θ, G.grow lam φ), fun _ => 1), Ω) η v w t i
    have h2 := hasDerivAt_lineSum (a := a) hK hG (rowMap_rmsGroups (grp := grp) hε a) hlam θ
      η.1.1.1 φ η.1.1.2 v w t (c := fun ρ j => (1 + ρ * η.1.2 j) * (Ω j i + ρ * η.2 j i))
      (c' := fun j => η.1.2 j * Ω j i + η.2 j i) fun j => by
        have e1 : HasDerivAt (fun ρ : ℝ => 1 + ρ * η.1.2 j) (η.1.2 j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.1.2 j)).const_add 1
        have e2 : HasDerivAt (fun ρ : ℝ => Ω j i + ρ * η.2 j i) (η.2 j i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.2 j i)).const_add (Ω j i)
        refine (e1.fun_mul e2).congr_deriv ?_
        ring
    refine (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_))).trans ?_
    · have h3 : lineNumber K G a lam θ η.1.1.1 φ η.1.1.2 v w t ρ = fun l => a.unit lam⁻¹
          * (a.fn (((v + ρ • w) * G.col (G.grow lam φ + ρ • η.1.1.2)) t l)
            * K.val (θ + ρ • η.1.1.1) (v + ρ • w) t l) := rfl
      show ∑ j, (1 + ρ * η.1.2 j) * rmsGroups grp ε (fun l =>
          a.fn (((v + ρ • w) * G.col (G.grow lam φ + ρ • η.1.1.2)) t l)
            * K.val (θ + ρ • η.1.1.1) (v + ρ • w) t l) j * (Ω j i + ρ * η.2 j i)
        = ∑ j, rmsGroups grp (fun b => ε b * a.unit lam⁻¹ ^ 2)
            (lineNumber K G a lam θ η.1.1.1 φ η.1.1.2 v w t ρ) j
          * ((1 + ρ * η.1.2 j) * (Ω j i + ρ * η.2 j i))
      rw [h3, rmsGroups_smul grp ε hu]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [zero_mul, add_zero, one_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        smul_eq_mul]
      rw [Finset.sum_add_distrib, mul_add, ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam.ne', one_mul,
        Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _) rfl

end Motion

end LinearHybrid
