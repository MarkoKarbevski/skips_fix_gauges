import LinearHybrid.Layers.GatedForm
import LinearHybrid.Words.Defs

/-!
# A layer with output gates behind an identity skip, with free numbers of the gates

Paper, proof of Theorem 10, "Words with free numbers": the weights of the output gates of the first
layer are multiplied by `λ`, and the numbers of the gates become free. The first layer adds its
output to the hidden state, `h_1 = h_0 + 𝓛(χ(h_0))`. This file is the counterpart of
`Layers/GatedStep.lean` for this case.

* `skipOut`, `skipMove`, `skipMap`: the state `h_1`, its motion and the left side of the equation of
  a flat direction, times `μ = 1/λ`, as functions of `μ`, of `h_0` and of the numbers `ς` of the
  gates; `analyticAt_skipMap`.
* `GatedForm.skip_eq`: at the true numbers they are those of the network.
* `tableMap`: the equations of all sequences of words together, as a function of `μ`, of the table
  and of one number for every word and every gate.
* `GatedForm.exists_table`: from a table with free numbers to one with the true numbers.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

section SkipMap

variable (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ) (χ : Normalization)
  (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (r : Rest T d)

/-- **The state after the first layer,** `h_1 = h + y`, at `p = (μ, h, ς)`. -/
noncomputable def skipOut (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) : Matrix T d ℝ :=
  p.2.1 + stepOut K G a m χ θ φ Ω p

/-- **The motion of this state, times `μ`,** when `h` moves by `x.1`, the weights of the core and of
the gates along `x.2.1`, and the matrix `Ω` in the place of `W_O` along `x.2.2`. -/
noncomputable def skipMove (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    (Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ)) →ₗ[ℝ] Matrix T d ℝ where
  toFun x := p.1 • x.1 + (rowsMove (m p.1) (stepNum K G a χ θ φ p)
      (gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 x.1, x.2.1)) * Ω
    + p.1 • (onRows (m p.1) (stepNum K G a χ θ φ p) * x.2.2))
  map_add' x y := by
    have h1 : ((fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 (x + y).1, (x + y).2.1) :
        Matrix T d ℝ × (K.Wt d × G.Wt d))
        = (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 x.1, x.2.1)
          + (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 y.1, y.2.1) :=
      Prod.ext (map_add _ _ _) rfl
    have h2 : (x + y).2.2 = x.2.2 + y.2.2 := rfl
    have h3 : (x + y).1 = x.1 + y.1 := rfl
    rw [h1, h2, h3]
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c x := by
    have h1 : ((fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 (c • x).1, (c • x).2.1) :
        Matrix T d ℝ × (K.Wt d × G.Wt d))
        = c • (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 x.1, x.2.1) :=
      Prod.ext (map_smul _ _ _) rfl
    have h2 : (c • x).2.2 = c • x.2.2 := rfl
    have h3 : (c • x).1 = c • x.1 := rfl
    rw [h1, h2, h3]
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply,
      smul_comm c p.1]

/-- **The left side of the equation of a flat direction, times `μ`,** as a function of `p = (μ, h,
ς)`. The unknowns are the motion of the hidden state `h`, a direction of the weights of the core and
of the gates, the motion of `Ω`, and a direction of the later weights. -/
noncomputable def skipMap (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    (Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) →ₗ[ℝ] r.Y where
  toFun x := fderiv ℝ r.B (skipOut K G a m χ θ φ Ω p) (skipMove K G a m χ θ φ Ω p (x.1, x.2.1))
    + p.1 • r.R (skipOut K G a m χ θ φ Ω p) x.2.2
  map_add' x y := by
    have h1 : (((x + y).1, (x + y).2.1) : Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ))
        = (x.1, x.2.1) + (y.1, y.2.1) := rfl
    have h2 : (x + y).2.2 = x.2.2 + y.2.2 := rfl
    rw [h1, h2]
    simp only [map_add, smul_add]
    abel
  map_smul' c x := by
    have h1 : (((c • x).1, (c • x).2.1) : Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ))
        = c • (x.1, x.2.1) := rfl
    have h2 : (c • x).2.2 = c • x.2.2 := rfl
    rw [h1, h2]
    simp only [map_smul, smul_add, RingHom.id_apply, smul_comm c p.1]

/-- **The equations of a flat direction on all sequences of words,** times `μ`, as a function of
`μ`, of the table and of one number for every word and every gate. The first unknown is the motion
of the table. -/
noncomputable def tableMap (V : Type) (p : ℝ × Matrix V d ℝ × (V × J → ℝ)) :
    (Matrix V d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) →ₗ[ℝ] ((T → V) → r.Y) where
  toFun x c := skipMap K G a m χ θ φ Ω r
    (p.1, p.2.1.submatrix c id, fun i => p.2.2 (c i.1, i.2)) (x.1.submatrix c id, x.2)
  map_add' x y := funext fun c => by
    show skipMap K G a m χ θ φ Ω r _ ((x.1.submatrix c id, x.2) + (y.1.submatrix c id, y.2)) = _
    rw [map_add]
    rfl
  map_smul' k x := funext fun c => by
    show skipMap K G a m χ θ φ Ω r _ (k • (x.1.submatrix c id, x.2)) = _
    rw [map_smul]
    rfl

end SkipMap

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ} {χ : Normalization}
  {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ} {r : Rest T d}

/-- **The equation of a flat direction is analytic in `p`,** where the map `m` of the rows is. -/
theorem analyticAt_skipMap (hχ : χ.Pos) (hK : K.Analytic) (hr : r.Analytic)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hp : ∀ t, AnalyticAt ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (p.1, stepNum K G a χ θ φ p t))
    (x : Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    AnalyticAt ℝ (fun p => skipMap K G a m χ θ φ Ω r p x) p := by
  obtain ⟨w, η, u⟩ := x
  have h1 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq h1 rfl
  have hς : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hw : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 w) p :=
    analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)) h1
      analyticAt_const
  have hF := analyticAt_stepNum (G := G) (a := a) (θ := θ) (φ := φ) hχ hK p
  have hM : AnalyticAt ℝ (fun p => onRows (m p.1) (stepNum K G a χ θ φ p)) p :=
    analyticAt_onRows (μ := fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.1) hp analyticAt_fst hF
  have hF' : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 w, η.1)) p :=
    analyticAt_gatedMove hK analyticAt_fst hv hς hw η.1
  have hD : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      rowsMove (m p.1) (stepNum K G a χ θ φ p) (gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 w, η.1))) p :=
    analyticAt_rowsMove (μ := fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.1) hp analyticAt_fst
      hF hF'
  have hout : AnalyticAt ℝ (skipOut K G a m χ θ φ Ω) p :=
    h1.fun_add (analyticAt_matrix_mul hM analyticAt_const)
  have hmove : AnalyticAt ℝ (fun p => skipMove K G a m χ θ φ Ω p (w, η)) p :=
    (analyticAt_fst.fun_smul (analyticAt_const (v := w))).fun_add
      ((analyticAt_matrix_mul hD (analyticAt_const (v := Ω))).fun_add
        (analyticAt_fst.fun_smul (analyticAt_matrix_mul hM (analyticAt_const (v := η.2)))))
  exact (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) hout hmove).fun_add
    (analyticAt_fst.fun_smul ((hr.motion u _ (Set.mem_univ _)).comp_of_eq hout rfl))

/-! ### The true numbers of the gates -/

omit [Fintype T] in
/-- The rows of `χ(h)` are those of `h`, one by one: the state of a sequence of words. -/
theorem map_submatrix {T' : Type} (χ : Normalization) (E : Matrix T' d ℝ) (c : T → T') :
    χ.map (E.submatrix c id) = (χ.map E).submatrix c id := by
  cases χ <;> rfl

/-- The derivative of the network with the first layer in front of the rest. -/
private theorem fderiv_skip {s : LayerSpec T d} (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (hχ : χ.Pos) (hr : r.Analytic)
    (q : s.Wt) (h w : Matrix T d ℝ) :
    fderiv ℝ (r.skip s χ q).B h w = fderiv ℝ r.B (h + s.out q (χ.map h))
      (w + fderiv ℝ (s.out q) (χ.map h)
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w)) := by
  have h1 : HasFDerivAt (χ.map : Matrix T d ℝ → Matrix T d ℝ) (fderiv ℝ χ.map h) h :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (s.out q) (fderiv ℝ (s.out q) (χ.map h)) (χ.map h) := by
    have h3 : AnalyticAt ℝ (s.out q) (χ.map h) :=
      (hs (q, χ.map h) (Set.mem_univ _)).comp_of_eq (f := fun v : Matrix T d ℝ => (q, v))
        (analyticAt_const.prod analyticAt_id) rfl
    exact h3.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt r.B (fderiv ℝ r.B (h + s.out q (χ.map h))) (h + s.out q (χ.map h)) :=
    (hr.output _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt (fun h : Matrix T d ℝ => h + s.out q (χ.map h))
      (ContinuousLinearMap.id ℝ (Matrix T d ℝ)
        + (fderiv ℝ (s.out q) (χ.map h)).comp (fderiv ℝ χ.map h)) h :=
    (hasFDerivAt_id h).add (h2.comp h h1)
  exact DFunLike.congr_fun (h3.comp h h4).fderiv w

/-- A factor `λ` in front of a linear map and of the other terms. -/
private theorem smul_aux {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] Y) (w z : E) (y : Y) {lam : ℝ}
    (hlam : lam ≠ 0) : L (w + lam • z) + y = lam • (L (lam⁻¹ • w + z) + lam⁻¹ • y) := by
  rw [map_add, map_smul, map_add, map_smul, smul_add, smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ hlam, one_smul, one_smul]

namespace GatedForm

variable {s : LayerSpec T d} {extra : ℕ}

/-- **At the true numbers of the gates** the equation with free numbers is that of the network whose
first layer has the weights `F.wt λ θ φ Ω`. -/
theorem skip_eq (F : GatedForm s K G a m extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (hχ : χ.Pos) (hr : r.Analytic)
    {lam : ℝ} (hlam : 0 < lam) (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (h w : Matrix T d ℝ)
    (η : s.Wt) (u : r.U) :
    fderiv ℝ (r.skip s χ (F.wt lam θ φ Ω)).B h w + (r.skip s χ (F.wt lam θ φ Ω)).R h (η, u)
      = lam • skipMap K G a m χ θ φ Ω r
          (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2))
            (w, F.dir lam Ω η, u) := by
  have h1 : (r.skip s χ (F.wt lam θ φ Ω)).R h (η, u)
      = fderiv ℝ r.B (h + s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (h + s.out (F.wt lam θ φ Ω) (χ.map h)) u := rfl
  have h2 := F.move_eq lam θ φ Ω (χ.map h)
    (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w) η hlam
  have h3 : lam • skipMap K G a m χ θ φ Ω r
          (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2))
            (w, F.dir lam Ω η, u)
      = lam • (fderiv ℝ r.B (h + onRows (m lam⁻¹)
            (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω)
          (lam⁻¹ • w + (rowsMove (m lam⁻¹)
              (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
              (gatedMove K G a θ φ lam⁻¹ (χ.map h) (trueNumbers G lam φ (χ.map h))
                (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, (F.dir lam Ω η).1)) * Ω
            + lam⁻¹ • (onRows (m lam⁻¹)
                (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
                  * (F.dir lam Ω η).2)))
        + lam⁻¹ • r.R (h + onRows (m lam⁻¹)
            (gatedVal K G a θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω) u) := rfl
  have h5 : fderiv ℝ r.B (h + s.out (F.wt lam θ φ Ω) (χ.map h))
        (w + fderiv ℝ (s.out (F.wt lam θ φ Ω)) (χ.map h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w))
      + (fderiv ℝ r.B (h + s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (h + s.out (F.wt lam θ φ Ω) (χ.map h)) u)
      = lam • skipMap K G a m χ θ φ Ω r
          (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2))
            (w, F.dir lam Ω η, u) := by
    rw [← add_assoc, ← map_add, add_assoc w, add_comm (fderiv ℝ (s.out _) _ _), h2, h3,
      ← F.out_eq lam θ φ Ω (χ.map h) hlam]
    exact smul_aux _ _ _ _ hlam.ne'
  exact (congrArg₂ (fun x y : r.Y => x + y) (fderiv_skip hs hχ hr _ h w) h1).trans h5

/-- A space that a linear map takes into `S` has at most the dimension of `S` plus that of the
kernel. -/
private theorem finrank_le_of_map' {V W : Type*} [AddCommGroup V] [Module ℝ V]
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

/-- **From a table with free numbers to one with the true numbers.** Suppose that the gates have
rates that tell them apart at some row `y`, and that the map `m` of the rows is analytic at `μ = 0`,
everywhere or where no entry vanishes; in the second case every number of the core is different from
zero at some state with equal rows. If the flat directions on all sequences of words form a space of
dimension at most `ρ` for `μ = 1`, some table and some free numbers, then for some large weights of
the gates and some table they do so, up to `extra`, at the true numbers. -/
theorem exists_table [Nonempty T] [DecidableEq T] {V : Type} [Fintype V] [DecidableEq V]
    [Nonempty V] (F : GatedForm s K G a m extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (hχ : χ.Pos) (hK : K.Analytic)
    (hm : RowMap m) (hr : r.Analytic) {y : d → ℝ} (hy : ∀ j, 0 < (y ᵥ* G.col φ) j)
    (hyi : LinearIndependent ℚ (y ᵥ* G.col φ))
    (h0 : (∀ x, AnalyticAt ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (0, x))
      ∨ ∀ i : T × J, ∃ x : d → ℝ, K.val θ (Matrix.of fun _ => x) i.1 i.2 ≠ 0)
    {E₀ : Matrix V d ℝ} {ς₀ : V × J → ℝ} {ρ : ℕ}
    (hρ : Module.finrank ℝ (LinearMap.ker (tableMap K G a m χ θ φ Ω r V (1, E₀, ς₀))) ≤ ρ) :
    ∃ (E : Matrix V d ℝ) (lam : ℝ),
      Module.finrank ℝ ((r.skip s χ (F.wt lam θ φ Ω)).wordPairs E) ≤ ρ + extra := by
  classical
  -- the arguments of the gates on a sequence of words are those of its words
  have harg : ∀ (E : Matrix V d ℝ) (c : T → V) (t : T) (j : J),
      (χ.map (E.submatrix c id) * G.col φ) t j = (χ.map E * G.col φ) (c t) j := by
    intro E c t j
    rw [map_submatrix]
    rfl
  -- a small set of tables on which everything is analytic, also at `μ = 0`
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ : ∃ 𝒳 : Set (Matrix V d ℝ), IsOpen 𝒳 ∧ IsPreconnected 𝒳
      ∧ 𝒳.Nonempty ∧ (∀ E ∈ 𝒳, ∀ v j, 0 < (χ.map E * G.col φ) v j)
      ∧ ∀ E ∈ 𝒳, ∀ ς : V × J → ℝ, (∀ i, 0 < ς i) → ∀ (μ : ℝ) (c : T → V) (t : T),
        AnalyticAt ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (μ, stepNum K G a χ θ φ
          (μ, E.submatrix c id, fun i => ς (c i.1, i.2)) t) := by
    rcases h0 with h0 | h0
    · obtain ⟨𝒳, h1, h2, h3, h4, -⟩ := exists_nhd_of_gates (T := V) (ι := Unit) hχ hy
        (f := fun _ _ => 1) (fun _ => analyticOnNhd_const) fun _ => ⟨0, one_ne_zero⟩
      refine ⟨𝒳, h1, h2, h3, h4, fun E _ ς _ μ c t => ?_⟩
      by_cases hμ : μ = 0
      · subst hμ
        exact h0 _
      · exact hm.analyticAt μ _ (Or.inl hμ)
    · obtain ⟨𝒳, h1, h2, h3, h4, h5⟩ := exists_nhd_of_gates (T := V) (ι := (T → V) × T × J) hχ hy
        (f := fun i v => K.val θ (v.submatrix i.1 id) i.2.1 i.2.2)
        (fun i v _ => analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq
          (f := fun v : Matrix V d ℝ => v.submatrix i.1 id)
          (analyticAt_matrix fun t l => analyticAt_entry analyticAt_id (i.1 t) l) rfl) _ _)
        fun i => by
          obtain ⟨x, hx⟩ := h0 (i.2.1, i.2.2)
          exact ⟨Matrix.of fun _ => x, hx⟩
      refine ⟨𝒳, h1, h2, h3, h4, fun E hE ς hς μ c t => hm.analyticAt μ _ (Or.inr fun j => ?_)⟩
      refine mul_ne_zero (a.level_ne_zero ?_ (hς (c t, j)).ne') ?_
      · show (χ.map (E.submatrix c id) * G.col φ) t j ≠ 0
        rw [harg]
        exact (h4 E hE (c t) j).ne'
      · show K.val θ (χ.map (E.submatrix c id)) t j ≠ 0
        rw [map_submatrix]
        exact h5 E hE (c, t, j)
  have h𝒱o : IsOpen {ς : V × J → ℝ | ∀ i, 0 < ς i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h𝒱 : IsPreconnected {ς : V × J → ℝ | ∀ i, 0 < ς i} := Convex.isPreconnected
    fun _ hx _ hy _ _ ha hb hab i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab
  -- the equations of all sequences are analytic
  have han : ∀ (x : Matrix V d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U)
      (p : ℝ × Matrix V d ℝ × (V × J → ℝ)), (∀ (c : T → V) (t : T),
        AnalyticAt ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (p.1, stepNum K G a χ θ φ
          (p.1, p.2.1.submatrix c id, fun i => p.2.2 (c i.1, i.2)) t)) →
      AnalyticAt ℝ (fun p => tableMap K G a m χ θ φ Ω r V p x) p := by
    intro x p hp
    refine analyticAt_pi_iff.2 fun c => ?_
    have h1 : AnalyticAt ℝ (fun p : ℝ × Matrix V d ℝ × (V × J → ℝ) =>
        ((p.1, p.2.1.submatrix c id, fun i : T × J => p.2.2 (c i.1, i.2)) :
          ℝ × Matrix T d ℝ × (T × J → ℝ))) p := by
      refine analyticAt_fst.prod (AnalyticAt.prod ?_ ?_)
      · exact analyticAt_matrix fun t l => analyticAt_entry
          (analyticAt_fst.comp analyticAt_snd) (c t) l
      · exact analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1
          (analyticAt_snd.comp analyticAt_snd) (c i.1, i.2)
    exact (analyticAt_skipMap (Ω := Ω) hχ hK hr (hp c) (x.1.submatrix c id, x.2)).comp_of_eq h1 rfl
  -- a complement of the kernel at `μ = 1`
  set N₀ := LinearMap.ker (tableMap K G a m χ θ φ Ω r V (1, E₀, ς₀)) with hN₀
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl N₀
  have hU₀ : Function.Injective ((tableMap K G a m χ θ φ Ω r V (1, E₀, ς₀)) ∘ₗ U.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h1 : (x : Matrix V d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) ∈ N₀ ⊓ U := ⟨hx, x.2⟩
    rwa [hU.inf_eq_bot, Submodule.mem_bot] at h1
  -- at `μ = 1` the equations are injective on it for generic tables and numbers
  have h1 := generically_injective (P := Matrix V d ℝ × (V × J → ℝ))
    (fun q => (tableMap K G a m χ θ φ Ω r V (1, q)) ∘ₗ U.subtype)
    (fun x q _ => (han x (1, q) fun c t => hm.analyticAt 1 _ (Or.inl one_ne_zero)).comp_of_eq
      (f := fun q : Matrix V d ℝ × (V × J → ℝ) => ((1 : ℝ), q))
        (analyticAt_const.prod analyticAt_id) rfl) (p₀ := (E₀, ς₀)) hU₀
  obtain ⟨⟨E₁, ς₁⟩, ⟨hE₁, hς₁⟩, h2⟩ := exists_mem_open_of_generically h1 (h𝒳.prod h𝒱o)
    (hne.prod ⟨fun _ => 1, fun _ => one_pos⟩)
  -- so they are at the true numbers of some table, for large weights of the gates
  have h3 := eventually_exists_injective_of_gates (T := V) hχ hyi h𝒳 h𝒳c hz h𝒱 (fun _ => one_pos)
    (𝒯 := fun p => (tableMap K G a m χ θ φ Ω r V p) ∘ₗ U.subtype)
    (fun x p hp' => han x p fun c t => hp p.2.1 hp'.2.1 p.2.2 hp'.2.2 p.1 c t)
    ⟨E₁, hE₁, ς₁, hς₁, h2⟩
  obtain ⟨lam, ⟨E, -, hinj⟩, hlam⟩ := (h3.and (eventually_gt_atTop 0)).exists
  refine ⟨E, lam, ?_⟩
  set p₁ : ℝ × Matrix V d ℝ × (V × J → ℝ) :=
    (lam⁻¹, E, fun i => Real.sigmoid (lam * (χ.map E * G.col φ) i.1 i.2)) with hp₁
  have h4 : Module.finrank ℝ (LinearMap.ker (tableMap K G a m χ θ φ Ω r V p₁)) ≤ ρ := by
    refine (finrank_le_of_disjoint_compl hU ((Submodule.eq_bot_iff _).2 fun x hx => ?_)).trans hρ
    have h5 : (⟨x, hx.2⟩ : U) = 0 := (injective_iff_map_eq_zero _).1 hinj ⟨x, hx.2⟩ hx.1
    exact congrArg Subtype.val h5
  -- the flat directions of the network satisfy these equations
  let Λ : (Matrix V d ℝ × s.Wt × r.U) →ₗ[ℝ]
      Matrix V d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.id.prodMap ((F.dir lam Ω).prodMap LinearMap.id)
  have h5 : ∀ x : Matrix V d ℝ × s.Wt × r.U, x ∈ (r.skip s χ (F.wt lam θ φ Ω)).wordPairs E →
      Λ x ∈ LinearMap.ker (tableMap K G a m χ θ φ Ω r V p₁) := by
    rintro ⟨δ, η, u⟩ hx
    refine LinearMap.mem_ker.2 (funext fun c => ?_)
    have h6 := F.skip_eq hs hχ hr hlam θ φ Ω (E.submatrix c id) (δ.submatrix c id) η u
    have h7 := (smul_eq_zero.1 (h6.symm.trans (hx c))).resolve_left hlam.ne'
    simp only [harg] at h7
    exact h7
  have h6 : Module.finrank ℝ (LinearMap.ker Λ) ≤ extra := by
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
  have h7 : Module.finrank ℝ ((r.skip s χ (F.wt lam θ φ Ω)).wordPairs E)
      ≤ Module.finrank ℝ (LinearMap.ker (tableMap K G a m χ θ φ Ω r V p₁)) + extra :=
    finrank_le_of_map' Λ h5 h6
  omega

end GatedForm

end LinearHybrid
