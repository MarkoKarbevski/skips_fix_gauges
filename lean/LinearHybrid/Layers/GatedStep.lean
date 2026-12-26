import LinearHybrid.Layers.GatedNumbers
import LinearHybrid.Layers.Undo
import LinearHybrid.Layers.WriteStep

/-!
# The step of the proof of Theorem 4 for a layer with output gates and free numbers

Paper, Appendix B.6, "(G2) at `k`" and "(G1) at `k`", and in the proof of Lemma 7 "The output
gates", "The change of basis" and "The memory". The output of the layer is `y = M(F) Ω`, with the
gated numbers `F` (`gatedVal`), a map `M` of the rows (`RowMap`) and the matrix `Ω` in the place of
`W_O`. After the layer follows a part `r` of the network.

* `stepMap`: the left side of equation (14), `D𝓑(y)[ẏ] + 𝓑̇(y)`, times `μ`, as a function of `μ =
  1/λ`, of the hidden state `h` and of the numbers `ς` of the gates; `analyticAt_stepMap`.
* `countMap`: the same for a motion `h Z` of the hidden state, equation (13).
* `GoodWeights`: what the step uses of the weights of the layer.
* `GoodWeights.count`: **(G2) with free numbers.**
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

section StepMap

variable (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ) (χ : Normalization)
  (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (r : Rest T d)

/-- The gated numbers at `p = (μ, h, ς)`. -/
noncomputable def stepNum (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) : Matrix T J ℝ :=
  gatedVal K G a θ φ (χ.map p.2.1) p.2.2

/-- The output of the layer at `p = (μ, h, ς)`. -/
noncomputable def stepOut (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) : Matrix T d ℝ :=
  onRows (m p.1) (stepNum K G a χ θ φ p) * Ω

/-- **The left side of equation (14), times `μ`,** as a function of `p = (μ, h, ς)`. The unknowns
are the motion of the input `v = χ(h)` of the layer, a direction of the weights of the core and of
the gates, the motion of `Ω`, and a direction of the later weights. -/
noncomputable def stepMap (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    (Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) →ₗ[ℝ] r.Y where
  toFun x := fderiv ℝ r.B (stepOut K G a m χ θ φ Ω p)
      (rowsMove (m p.1) (stepNum K G a χ θ φ p)
          (gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (x.1, x.2.1.1)) * Ω
        + p.1 • (onRows (m p.1) (stepNum K G a χ θ φ p) * x.2.1.2))
    + p.1 • r.R (stepOut K G a m χ θ φ Ω p) x.2.2
  map_add' x y := by
    have h1 : gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 ((x + y).1, (x + y).2.1.1)
        = gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (x.1, x.2.1.1)
          + gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (y.1, y.2.1.1) := by
      rw [← map_add]
      rfl
    have h2 : (x + y).2.1.2 = x.2.1.2 + y.2.1.2 := rfl
    have h3 : (x + y).2.2 = x.2.2 + y.2.2 := rfl
    rw [h1, h2, h3]
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c x := by
    have h1 : gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 ((c • x).1, (c • x).2.1.1)
        = c • gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (x.1, x.2.1.1) := by
      rw [← map_smul]
      rfl
    have h2 : (c • x).2.1.2 = c • x.2.1.2 := rfl
    have h3 : (c • x).2.2 = c • x.2.2 := rfl
    rw [h1, h2, h3]
    simp only [map_smul, map_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply,
      smul_comm c p.1]

/-- **The left side of equation (13), times `μ`,** for a motion `h Z` of the hidden state. -/
noncomputable def countMap (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) →ₗ[ℝ] r.Y :=
  (stepMap K G a m χ θ φ Ω r p).comp (LinearMap.prodMap
    { toFun := fun Z => fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 (p.2.1 * Z)
      map_add' := fun Z Z' => by rw [Matrix.mul_add, map_add]
      map_smul' := fun c Z => by rw [Matrix.mul_smul, map_smul, RingHom.id_apply] } LinearMap.id)

variable {K G a m χ θ φ Ω r}

/-- The gated numbers are analytic in `p`. -/
theorem analyticAt_stepNum (hχ : χ.Pos) (hK : K.Analytic) (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    AnalyticAt ℝ (stepNum K G a χ θ φ) p :=
  analyticAt_gatedVal hK ((Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq
    (analyticAt_fst.comp analyticAt_snd) rfl) (analyticAt_snd.comp analyticAt_snd)

/-- The map `M` at the gated numbers is analytic in `p`, for `μ ≠ 0` or where no gated number
vanishes. -/
theorem analyticAt_onRows_stepNum (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hp : p.1 ≠ 0 ∨ ∀ t j, stepNum K G a χ θ φ p t j ≠ 0) :
    AnalyticAt ℝ (fun p => onRows (m p.1) (stepNum K G a χ θ φ p)) p :=
  analyticAt_onRows (μ := fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.1)
    (fun t => hm.analyticAt _ _ (hp.imp id fun h => h t)) analyticAt_fst
      (analyticAt_stepNum hχ hK p)

/-- **Equation (14) is analytic in `p`,** along unknowns that are analytic in `p`. -/
theorem analyticAt_stepMap (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m) (hr : r.Analytic)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hp : p.1 ≠ 0 ∨ ∀ t j, stepNum K G a χ θ φ p t j ≠ 0)
    {w : ℝ × Matrix T d ℝ × (T × J → ℝ) → Matrix T d ℝ} (hw : AnalyticAt ℝ w p)
    (η : (K.Wt d × G.Wt d) × Matrix J d ℝ) (u : r.U) :
    AnalyticAt ℝ (fun p => stepMap K G a m χ θ φ Ω r p (w p, η, u)) p := by
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_fst.comp analyticAt_snd) rfl
  have hς : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hF := analyticAt_stepNum (G := G) (a := a) (θ := θ) (φ := φ) hχ hK p
  have hM := analyticAt_onRows_stepNum (G := G) (a := a) (θ := θ) (φ := φ) hχ hK hm hp
  have hy : AnalyticAt ℝ (stepOut K G a m χ θ φ Ω) p := analyticAt_matrix_mul hM analyticAt_const
  have hF' : AnalyticAt ℝ (fun p => gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (w p, η.1)) p :=
    analyticAt_gatedMove hK analyticAt_fst hv hς hw η.1
  have hD : AnalyticAt ℝ (fun p => rowsMove (m p.1) (stepNum K G a χ θ φ p)
      (gatedMove K G a θ φ p.1 (χ.map p.2.1) p.2.2 (w p, η.1))) p :=
    analyticAt_rowsMove (μ := fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.1)
      (fun t => hm.analyticAt _ _ (hp.imp id fun h => h t)) analyticAt_fst hF hF'
  have h1 := analyticAt_fderiv_apply (b := stepOut K G a m χ θ φ Ω)
    (hr.output _ (Set.mem_univ _)) hy
      ((analyticAt_matrix_mul hD (analyticAt_const (v := Ω))).fun_add
        (analyticAt_fst.fun_smul (analyticAt_matrix_mul hM (analyticAt_const (v := η.2)))))
  exact h1.fun_add (analyticAt_fst.fun_smul ((hr.motion u _ (Set.mem_univ _)).comp_of_eq hy rfl))

/-- Equation (13) is analytic in `p`. -/
theorem analyticAt_countMap (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m) (hr : r.Analytic)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hp : p.1 ≠ 0 ∨ ∀ t j, stepNum K G a χ θ φ p t j ≠ 0)
    (x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    AnalyticAt ℝ (fun p => countMap K G a m χ θ φ Ω r p x) p := by
  have h1 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  exact analyticAt_stepMap hχ hK hm hr hp (w := fun p =>
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 (p.2.1 * x.1))
      (analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)) h1
        (analyticAt_matrix_mul h1 analyticAt_const)) x.2.1 x.2.2

end StepMap

/-! ### Good weights -/

/-- **What the step uses of the weights of a layer,** the weights `θ` of its core, `φ` of its gates,
and the matrix `Ω` in the place of `W_O`: the core and the gates have no more than `s₁` and `s₂`
symmetries; no number `p_tj` vanishes for all inputs; every channel depends on more than its own
token; the map `M` of the rows turns the motions of equation (8) into motions of the same kind; the
arguments of the gates have rates that tell them apart; `Ω` has rank `d` and no zero row; and with
some free numbers the output of the layer sees all motions of its input. -/
structure GoodWeights (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ) (θ : K.Wt d)
    (φ : G.Wt d) (Ω : Matrix J d ℝ) (s₁ s₂ : ℕ) : Prop where
  pairs : Module.finrank ℝ (K.pairs θ) ≤ s₁
  still : Module.finrank ℝ (G.still φ) ≤ s₂
  value : ∀ i : T × J, ∃ v, K.val θ v i.1 i.2 ≠ 0
  varies : ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j
  passes : ∃ Ξ : K.pairs θ →ₗ[ℝ] (J → ℝ), ∀ (x : K.pairs θ) (t : T) (f : J → ℝ),
    fderiv ℝ (m 1) f (fun j => (x : K.Wt d × (T → J → ℝ)).2 t j * f j) = fun j => Ξ x j * m 1 f j
  rates : ∃ y : d → ℝ, (∀ j, 0 < (y ᵥ* G.col φ) j) ∧ LinearIndependent ℚ (y ᵥ* G.col φ)
  onto : Function.Surjective fun k : J → ℝ => k ᵥ* Ω
  rows : ∀ j, Ω j ≠ 0
  push : ∃ v ς, Function.Injective fun w : Matrix T d ℝ =>
    rowsMove (m 1) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς (w, 0)) * Ω

/-- The inverse of `a.quad`. -/
private noncomputable def den : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => z

private theorem quad_mul_den (a : Act) {z : ℝ} (hz : z ≠ 0) : a.quad z * den a z = 1 := by
  cases a
  · exact one_mul _
  · exact inv_mul_cancel₀ hz

private theorem den_ne_zero (a : Act) {z : ℝ} (hz : z ≠ 0) : den a z ≠ 0 := by
  cases a
  · exact one_ne_zero
  · exact hz

private theorem analyticAt_den (a : Act) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} {x₀ : P} (hf : AnalyticAt ℝ f x₀) : AnalyticAt ℝ (fun x => den a (f x)) x₀ := by
  cases a
  · exact analyticAt_const
  · exact hf

omit [Fintype T] in
/-- A row of the motion of the input depends only on the same row of the input. -/
private theorem tangent_congr {χ : Normalization} {Z : Matrix d d ℝ} {v v' : Matrix T d ℝ} {t : T}
    (h : v t = v' t) : tangent χ Z v t = tangent χ Z v' t := by
  have h1 : (v * Z) t = (v' * Z) t := by
    show v t ᵥ* Z = v' t ᵥ* Z
    rw [h]
  cases χ with
  | none => exact h1
  | rms ε =>
    show (v * Z) t - (((v * Z) t ⬝ᵥ v t) / (Fintype.card d : ℝ)) • v t
      = (v' * Z) t - (((v' * Z) t ⬝ᵥ v' t) / (Fintype.card d : ℝ)) • v' t
    rw [h1, h]

/-- **Two inputs with the same row at a token** at which a number `p_tj` differs, and the argument
of a gate does not vanish. -/
private theorem exists_differ {K : Core T J} (hK : K.Analytic) {θ : K.Wt d} {c : Matrix d J ℝ}
    {j : J} {y : d → ℝ} (hy : (y ᵥ* c) j ≠ 0) {t : T} {v₁ v₂ : Matrix T d ℝ} (h : v₁ t = v₂ t)
    (hne : K.val θ v₁ t j ≠ K.val θ v₂ t j) :
    ∃ v v' : Matrix T d ℝ, v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j ∧ (v * c) t j ≠ 0 := by
  classical
  -- the second input has the row `t` of the first one
  let u : Matrix T d ℝ × Matrix T d ℝ → Matrix T d ℝ := fun x =>
    Matrix.of fun s => if s = t then x.1 s else x.2 s
  have hu : AnalyticOnNhd ℝ u Set.univ := fun x _ => analyticAt_pi_iff.2 fun s => by
    by_cases hs : s = t
    · have e : (fun x : Matrix T d ℝ × Matrix T d ℝ => u x s) = fun x => x.1 s :=
        funext fun x => ite_eq_left hs
      rw [e]
      exact analyticAt_pi_iff.1 analyticAt_fst s
    · have e : (fun x : Matrix T d ℝ × Matrix T d ℝ => u x s) = fun x => x.2 s :=
        funext fun x => ite_eq_right hs
      rw [e]
      exact analyticAt_pi_iff.1 analyticAt_snd s
  have hKv := hK.val_right θ
  have h1 : Generically fun x : Matrix T d ℝ × Matrix T d ℝ =>
      K.val θ x.1 t j - K.val θ (u x) t j ≠ 0 := by
    refine ⟨fun x => K.val θ x.1 t j - K.val θ (u x) t j, fun x hx => ?_, ⟨(v₁, v₂), ?_⟩,
      fun _ hx => hx⟩
    · exact (analyticAt_entry ((hKv _ (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl) t j).fun_sub
        (analyticAt_entry ((hKv _ (Set.mem_univ _)).comp_of_eq (hu x hx) rfl) t j)
    · have e : u (v₁, v₂) = v₂ := funext fun s => by
        by_cases hs : s = t
        · subst hs
          exact (ite_eq_left rfl).trans h
        · exact ite_eq_right hs
      show K.val θ v₁ t j - K.val θ (u (v₁, v₂)) t j ≠ 0
      rw [e]
      exact sub_ne_zero.2 hne
  have h2 : Generically fun x : Matrix T d ℝ × Matrix T d ℝ => (x.1 * c) t j ≠ 0 :=
    ⟨fun x => (x.1 * c) t j, fun x _ => analyticAt_mul_apply
      (fun l => analyticAt_entry analyticAt_fst t l) fun _ => analyticAt_const,
        ⟨(Matrix.of fun _ => y, 0), hy⟩, fun _ hx => hx⟩
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists_mem
  exact ⟨x.1, u x, (ite_eq_left rfl).symm, sub_ne_zero.1 hx1, hx2⟩

section Count

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ} {χ : Normalization}
  {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ} {r : Rest T d}

/-- **The gates stand still** (Lemma 7, "The output gates" and "The change of basis"): if the
motions `ż` of the arguments of the gates satisfy `ż_tj a.quad(z_tj) / p_tj = ψ_tj` with constants
`ψ` near some hidden state, then `Z ∈ 𝔤` and the columns of the gates move by `-Z c`. -/
private theorem gates_still [Nonempty J] (hχ : χ.Pos) (hK : K.Analytic) {y : d → ℝ}
    (hy : ∀ j, 0 < (y ᵥ* G.col φ) j)
    (hvar : ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0) {Z : Matrix d d ℝ} {φ' : G.Wt d}
    {ψ : T → J → ℝ} (h : ∀ h ∈ 𝒳, ∀ t j,
      (tangent χ Z (χ.map h) * G.col φ + χ.map h * G.dotCol φ φ') t j
          * a.quad ((χ.map h * G.col φ) t j) / K.val θ (χ.map h) t j = ψ t j) :
    Z ∈ χ.lie d ∧ G.dotCol φ φ' = -(Z * G.col φ) := by
  have hKv := hK.val_right θ
  -- `ż = ψ p z` (or `ψ p`), first for the inputs `χ(h)`, then for all inputs
  have h1 : ∀ t j (v : Matrix T d ℝ), (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
      - ψ t j * (K.val θ v t j * den a ((v * G.col φ) t j)) = 0 := by
    intro t j
    refine eq_zero_of_nhd hχ (f := fun v : Matrix T d ℝ =>
      (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
        - ψ t j * (K.val θ v t j * den a ((v * G.col φ) t j))) (fun v hv => ?_) h𝒳 hne
          fun h' hh' => ?_
    · have e1 : ∀ c : Matrix d J ℝ, AnalyticAt ℝ (fun v : Matrix T d ℝ => (v * c) t j) v := fun c =>
        analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t l) fun _ => analyticAt_const
      have e2 : AnalyticAt ℝ (fun v : Matrix T d ℝ => (tangent χ Z v * G.col φ) t j) v :=
        analyticAt_mul_apply (fun l => analyticAt_entry (analyticAt_tangent χ Z analyticAt_id) t l)
          fun _ => analyticAt_const
      exact (e2.fun_add (e1 (G.dotCol φ φ'))).fun_sub (analyticAt_const.fun_mul
        ((analyticAt_entry (hKv v hv) t j).fun_mul (analyticAt_den a (e1 (G.col φ)))))
    · have e1 := h h' hh' t j
      have e2 := hp h' hh' (t, j)
      have e3 := quad_mul_den a (hz h' hh' t j).ne'
      dsimp only at e2 ⊢
      rw [← e1]
      field_simp
      linear_combination (-(tangent χ Z (χ.map h') * G.col φ + χ.map h' * G.dotCol φ φ') t j) * e3
  refine mem_lie_of_tangent (T := T) (fun j => (hy j).ne') fun j => ?_
  -- the numbers `p` differ at two inputs with the same row, so `ψ = 0`
  obtain ⟨t, v₁, v₂, hv, hne'⟩ := hvar j
  obtain ⟨v, v', hvv, hpp, hzv⟩ := exists_differ hK (hy j).ne' hv hne'
  have h2 : ψ t j = 0 := by
    have e1 := h1 t j v
    have e2 := h1 t j v'
    have e3 : ∀ c : Matrix d J ℝ, (v * c) t j = (v' * c) t j := fun c => by
      show v t ⬝ᵥ _ = v' t ⬝ᵥ _
      rw [hvv]
    have e4 : (tangent χ Z v * G.col φ) t j = (tangent χ Z v' * G.col φ) t j := by
      show tangent χ Z v t ⬝ᵥ _ = tangent χ Z v' t ⬝ᵥ _
      rw [tangent_congr hvv]
    rw [Matrix.add_apply, ← e3, ← e3, ← e4] at e2
    rw [Matrix.add_apply] at e1
    have e5 : ψ t j * ((K.val θ v t j - K.val θ v' t j) * den a ((v * G.col φ) t j)) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 e5).resolve_right (mul_ne_zero (sub_ne_zero.2 hpp) (den_ne_zero a hzv))
  exact ⟨t, fun v => by simpa only [h2, zero_mul, sub_zero] using h1 t j v⟩

omit [Fintype T] in
/-- `countMap` for `μ = 1`. -/
private theorem countMap_one (h : Matrix T d ℝ) (ς : T × J → ℝ)
    (x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    countMap K G a m χ θ φ Ω r (1, h, ς) x
      = fderiv ℝ r.B (onRows (m 1) (gatedVal K G a θ φ (χ.map h) ς) * Ω)
          (rowsMove (m 1) (gatedVal K G a θ φ (χ.map h) ς)
              (gatedMove K G a θ φ 1 (χ.map h) ς
                (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * x.1), x.2.1.1)) * Ω
            + onRows (m 1) (gatedVal K G a θ φ (χ.map h) ς) * x.2.1.2)
        + r.R (onRows (m 1) (gatedVal K G a θ φ (χ.map h) ς) * Ω) x.2.2 := by
  show fderiv ℝ r.B _ (_ + (1 : ℝ) • _) + (1 : ℝ) • _ = _
  rw [one_smul, one_smul]
  rfl

/-- **(G2) with free numbers, one solution:** a solution `(Z, η, u)` of equation (13) with free
numbers consists of a matrix `Z ∈ 𝔤`, a pair of equation (8) and a direction along which the gates
stand still, both up to the change of basis `Z`, and of a pair `(Z', u)` of equation (13) for the
later part of the network. -/
private theorem countMap_free [Nonempty T] [Nonempty J] {s₁ s₂ : ℕ}
    (hg : GoodWeights K G a m θ φ Ω s₁ s₂) (hχ : χ.Pos) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hm : RowMap m) (hr : r.Analytic) (hreg : r.Regular)
    {Ξ : K.pairs θ →ₗ[ℝ] (J → ℝ)} (hΞ : ∀ (x : K.pairs θ) (t : T) (f : J → ℝ),
      fderiv ℝ (m 1) f (fun j => (x : K.Wt d × (T → J → ℝ)).2 t j * f j) = fun j => Ξ x j * m 1 f j)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0)
    {x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U}
    (hx : ∀ h ∈ 𝒳, ∀ ς : T × J → ℝ, (∀ i, 0 < ς i) → countMap K G a m χ θ φ Ω r (1, h, ς) x = 0) :
    x.1 ∈ χ.lie d ∧ x.2.1.1.2 + ((x.1 * φ.1, 0) : G.Wt d) ∈ G.still φ ∧
      ∃ (η : K.pairs θ) (w : r.pairs),
        (η : K.Wt d × (T → J → ℝ)).1 = x.2.1.1.1 + ((x.1 * θ.1, 0) : K.Wt d) ∧
        x.2.1.2 = Ω * (w : Matrix d d ℝ × r.U).1 - Matrix.of (fun j i => Ξ η j * Ω j i) ∧
        (w : Matrix d d ℝ × r.U).2 = x.2.2 := by
  classical
  obtain ⟨Z, ⟨⟨θ', φ'⟩, Ω'⟩, u⟩ := x
  obtain ⟨y, hy, -⟩ := hg.rates
  -- the equation holds for all numbers of the gates, as it is analytic in them
  have h0 : ∀ h ∈ 𝒳, ∀ ς : T × J → ℝ,
      countMap K G a m χ θ φ Ω r (1, h, ς) (Z, ((θ', φ'), Ω'), u) = 0 := by
    intro h hh ς
    have h1 : AnalyticOnNhd ℝ (fun ς : T × J → ℝ =>
        countMap K G a m χ θ φ Ω r (1, h, ς) (Z, ((θ', φ'), Ω'), u)) Set.univ := fun ς _ =>
      (analyticAt_countMap (p := (1, h, ς)) hχ hK hm hr (Or.inl one_ne_zero) _).comp_of_eq
        (f := fun ς : T × J → ℝ => ((1 : ℝ), h, ς))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have h2 : IsOpen {ς : T × J → ℝ | ∀ i, 0 < ς i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ fun _ => 1) (Filter.eventually_of_mem (h2.mem_nhds fun _ => one_pos)
        fun ς hς => hx h hh ς hς) (Set.mem_univ ς)
  -- the motions of the arguments of the gates and of the numbers `p`, and `ξ` and `ψ` of equation
  -- (7)
  let zd : Matrix T d ℝ → Matrix T J ℝ := fun v => tangent χ Z v * G.col φ + v * G.dotCol φ φ'
  let pd : Matrix T d ℝ → Matrix T J ℝ := fun v =>
    fderiv ℝ (K.val θ) v (tangent χ Z v) + K.dot θ v θ'
  let ξ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    pd v t j / K.val θ v t j + zd v t j * a.lin ((v * G.col φ) t j)
  let ψ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    zd v t j * a.quad ((v * G.col φ) t j) / K.val θ v t j
  -- the equation for all gated numbers `F`
  have h1 : ∀ h ∈ 𝒳, ∀ F : Matrix T J ℝ, fderiv ℝ r.B (onRows (m 1) F * Ω)
      (rowsMove (m 1) F (Matrix.of fun t j => ξ (χ.map h) t j * F t j
          - ψ (χ.map h) t j * F t j ^ 2) * Ω + onRows (m 1) F * Ω')
        + r.R (onRows (m 1) F * Ω) u = 0 := by
    intro h hh F
    obtain ⟨ς, hς, hς'⟩ := exists_numbers (a := a) (fun t j => (hz h hh t j).ne')
      (fun t j => hp h hh (t, j)) F
    have h2 := h0 h hh ς
    rw [countMap_one, hς, fderiv_map_mul hχ] at h2
    have h3 : gatedMove K G a θ φ 1 (χ.map h) ς (tangent χ Z (χ.map h), (θ', φ'))
        = Matrix.of fun t j => ξ (χ.map h) t j * F t j - ψ (χ.map h) t j * F t j ^ 2 :=
      funext fun t => funext fun j => hς' _ t j
    rw [← h3]
    exact h2
  -- `ξ` and `ψ` are constants
  obtain ⟨h₀, hh₀⟩ := hne
  have h2 : ∀ h ∈ 𝒳, ξ (χ.map h) = ξ (χ.map h₀) ∧ ψ (χ.map h) = ψ (χ.map h₀) := by
    intro h hh
    have h3 := eq_zero_of_after hr hreg hm hg.onto hg.rows
      (ξ := ξ (χ.map h) - ξ (χ.map h₀)) (ψ := ψ (χ.map h) - ψ (χ.map h₀)) fun F => by
        have e1 : (Matrix.of fun t j => (ξ (χ.map h) - ξ (χ.map h₀)) t j * F t j
            - (ψ (χ.map h) - ψ (χ.map h₀)) t j * F t j ^ 2 : Matrix T J ℝ)
              = (Matrix.of fun t j => ξ (χ.map h) t j * F t j - ψ (χ.map h) t j * F t j ^ 2)
                - Matrix.of fun t j => ξ (χ.map h₀) t j * F t j - ψ (χ.map h₀) t j * F t j ^ 2 :=
          funext fun t => funext fun j => by
            simp only [Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]
            ring
        have e2 := h1 h hh F
        have e3 := h1 h₀ hh₀ F
        rw [map_add, add_assoc] at e2 e3
        rw [e1, map_sub, Matrix.sub_mul, map_sub, eq_neg_of_add_eq_zero_left e2,
          eq_neg_of_add_eq_zero_left e3, sub_self]
    exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩
  -- the gates stand still
  obtain ⟨hZ, hφ'⟩ := gates_still (a := a) (φ' := φ') hχ hK hy hg.varies h𝒳 ⟨h₀, hh₀⟩ hz hp
    (ψ := ψ (χ.map h₀)) fun h hh t j => congrFun (congrFun (h2 h hh).2 t) j
  have h3 : ∀ v, zd v = 0 := by
    intro v
    show tangent χ Z v * G.col φ + v * G.dotCol φ φ' = 0
    rw [tangent_of_mem_lie hZ, hφ', Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hψ : ψ (χ.map h₀) = 0 := funext fun t => funext fun j => by
    show zd (χ.map h₀) t j * _ / _ = 0
    rw [h3, Matrix.zero_apply, zero_mul, zero_div]
  -- the numbers `p` move by multiples of themselves
  have h4 : ∀ v t j, (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v θ') t j
      = ξ (χ.map h₀) t j * K.val θ v t j := by
    intro v t j
    have e1 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (fderiv ℝ (K.val θ) v (v * Z)
        + K.dot θ v θ') t j - ξ (χ.map h₀) t j * K.val θ v t j) Set.univ := fun v hv => by
      have e2 : AnalyticAt ℝ (fun v : Matrix T d ℝ => fderiv ℝ (K.val θ) v (v * Z)) v :=
        analyticAt_fderiv_apply (hK.val_right θ v hv) analyticAt_id
          (analyticAt_matrix_mul analyticAt_id analyticAt_const)
      exact (analyticAt_entry (e2.fun_add (hK.dot θ θ' v hv)) t j).fun_sub
        (analyticAt_const.fun_mul (analyticAt_entry (hK.val_right θ v hv) t j))
    refine sub_eq_zero.1 (eq_zero_of_nhd hχ e1 h𝒳 ⟨h₀, hh₀⟩ (fun h hh => ?_) v)
    have e2 : ξ (χ.map h) t j = ξ (χ.map h₀) t j := congrFun (congrFun (h2 h hh).1 t) j
    have e3 := hp h hh (t, j)
    have e4 : ξ (χ.map h) t j = pd (χ.map h) t j / K.val θ (χ.map h) t j := by
      show _ + zd (χ.map h) t j * _ = _
      rw [h3, Matrix.zero_apply, zero_mul, add_zero]
    have e5 : pd (χ.map h) t j
        = (fderiv ℝ (K.val θ) (χ.map h) (χ.map h * Z) + K.dot θ (χ.map h) θ') t j := by
      show (fderiv ℝ (K.val θ) (χ.map h) (tangent χ Z (χ.map h)) + K.dot θ (χ.map h) θ') t j = _
      rw [tangent_of_mem_lie hZ]
    rw [sub_eq_zero, ← e5, ← e2, e4, div_mul_cancel₀ _ e3]
  let η : K.pairs θ := ⟨_, Core.mem_pairs_add hK h4⟩
  -- the later part of the network
  have h5 : ∀ F : Matrix T J ℝ, fderiv ℝ r.B (onRows (m 1) F * Ω)
      (onRows (m 1) F * (Matrix.of (fun j i => Ξ η j * Ω j i) + Ω'))
        + r.R (onRows (m 1) F * Ω) u = 0 := by
    intro F
    have e1 := h1 h₀ hh₀ F
    have e2 : rowsMove (m 1) F (Matrix.of fun t j => ξ (χ.map h₀) t j * F t j
        - ψ (χ.map h₀) t j * F t j ^ 2) * Ω
          = onRows (m 1) F * Matrix.of fun j i => Ξ η j * Ω j i := by
      have e3 : rowsMove (m 1) F (Matrix.of fun t j => ξ (χ.map h₀) t j * F t j
          - ψ (χ.map h₀) t j * F t j ^ 2) = Matrix.of fun t j => Ξ η j * onRows (m 1) F t j := by
        refine funext fun t => ?_
        have e4 : (Matrix.of (fun t j => ξ (χ.map h₀) t j * F t j
            - ψ (χ.map h₀) t j * F t j ^ 2) : Matrix T J ℝ) t = fun j => ξ (χ.map h₀) t j * F t j :=
          funext fun j => by
            rw [hψ]
            show ξ (χ.map h₀) t j * F t j - (0 : ℝ) * F t j ^ 2 = _
            rw [zero_mul, sub_zero]
        rw [rowsMove_apply, e4]
        exact hΞ η t (F t)
      rw [e3]
      refine Matrix.ext fun t i => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, ← Matrix.mul_add] at e1
    exact e1
  obtain ⟨Z', hZ', hw⟩ := exists_pair_of_after hr hreg hm hg.onto h5
  exact ⟨hZ, Gate.mem_still_add hG hφ', η, ⟨(Z', u), hw⟩, rfl, eq_sub_of_add_eq' hZ', rfl⟩

/-- **(G2) with free numbers:** the solutions of equation (13) form a space of dimension at most
`dim 𝔤`, plus the symmetries of the core and of the gates, plus the dimension of the pairs of the
later part of the network. -/
theorem GoodWeights.count [Nonempty T] [Nonempty J] {s₁ s₂ : ℕ}
    (hg : GoodWeights K G a m θ φ Ω s₁ s₂) (hχ : χ.Pos) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hm : RowMap m) (hr : r.Analytic) (hreg : r.Regular)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0) :
    Module.finrank ℝ (⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} :
          Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (countMap K G a m χ θ φ Ω r (1, p)) :
          Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U))
      ≤ χ.dim (Fintype.card d) + (s₁ + s₂) + Module.finrank ℝ r.pairs := by
  obtain ⟨Ξ, hΞ⟩ := hg.passes
  -- the solutions are the values of a linear map
  let Φ₁ : χ.lie d →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod (χ.lie d).subtype (LinearMap.prod (LinearMap.prod (LinearMap.prod
      ((undo θ.1).prod 0 ∘ₗ (χ.lie d).subtype) ((undo φ.1).prod 0 ∘ₗ (χ.lie d).subtype)) 0) 0)
  let Φ₂ : G.still φ →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod (LinearMap.prod 0 (G.still φ).subtype) 0) 0)
  let Φ₃ : K.pairs θ →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod
      (LinearMap.prod (LinearMap.fst ℝ _ _ ∘ₗ (K.pairs θ).subtype) 0)
      { toFun := fun η => -Matrix.of fun j i => Ξ η j * Ω j i
        map_add' := fun η η' => Matrix.ext fun j i => by
          show -(Ξ (η + η') j * Ω j i) = -(Ξ η j * Ω j i) + -(Ξ η' j * Ω j i)
          rw [map_add, Pi.add_apply]
          ring
        map_smul' := fun c η => Matrix.ext fun j i => by
          show -(Ξ (c • η) j * Ω j i) = c * -(Ξ η j * Ω j i)
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          ring }) 0)
  let Φ₄ : r.pairs →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod 0
      (follow Ω ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ r.pairs.subtype))
        (LinearMap.snd ℝ _ _ ∘ₗ r.pairs.subtype))
  let Φ := (Φ₁.coprod Φ₂).coprod (Φ₃.coprod Φ₄)
  have h1 : (⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} : Set (Matrix T d ℝ × (T × J → ℝ))),
      LinearMap.ker (countMap K G a m χ θ φ Ω r (1, p)) :
        Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U))
          ≤ LinearMap.range Φ := by
    intro x hx
    obtain ⟨hZ, hφ, η, w, e1, e2, e3⟩ := countMap_free hg hχ hK hG hm hr hreg hΞ h𝒳 hne hz hp
      fun h hh ς hς => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, hς⟩)
    refine ⟨((⟨x.1, hZ⟩, ⟨_, hφ⟩), (η, w)), ?_⟩
    refine Prod.ext ?_ (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_)
    · show (x.1 + 0) + (0 + 0) = x.1
      simp only [add_zero]
    · show (((-(x.1 * θ.1), 0) : K.Wt d) + 0) + ((η : K.Wt d × (T → J → ℝ)).1 + 0) = x.2.1.1.1
      rw [e1, add_zero, add_zero]
      refine Prod.ext ?_ ?_
      · show -(x.1 * θ.1) + (x.2.1.1.1.1 + x.1 * θ.1) = x.2.1.1.1.1
        abel
      · show (0 : K.E) + (x.2.1.1.1.2 + 0) = x.2.1.1.1.2
        rw [zero_add, add_zero]
    · show (((-(x.1 * φ.1), 0) : G.Wt d) + (x.2.1.1.2 + ((x.1 * φ.1, 0) : G.Wt d))) + (0 + 0)
        = x.2.1.1.2
      refine Prod.ext ?_ ?_
      · show (-(x.1 * φ.1) + (x.2.1.1.2.1 + x.1 * φ.1)) + (0 + 0) = x.2.1.1.2.1
        rw [add_zero, add_zero]
        abel
      · show ((0 : G.E) + (x.2.1.1.2.2 + 0)) + (0 + 0) = x.2.1.1.2.2
        simp only [zero_add, add_zero]
    · show (0 + 0) + (-(Matrix.of fun j i => Ξ η j * Ω j i) + Ω * (w : Matrix d d ℝ × r.U).1)
        = x.2.1.2
      rw [e2, add_zero, zero_add, neg_add_eq_sub]
    · show ((0 : r.U) + 0) + (0 + (w : Matrix d d ℝ × r.U).2) = x.2.2
      rw [e3]
      simp only [zero_add]
  refine (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le Φ).trans ?_)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Normalization.finrank_lie]
  have h2 := hg.pairs
  have h3 := hg.still
  omega

end Count

/-! ### (G1) with free numbers -/

/-- **Lemma 6 (a) for the output gates and linear maps:** if a linear map that depends analytically
on `μ = 1/λ`, on the hidden state and on the numbers of the gates is injective for `μ = 1` and some
free numbers, then it is injective at the true numbers, for all large `λ` and some hidden state. (It
follows from (b), used for a determinant.) -/
theorem eventually_exists_injective_of_gates {χ : Normalization} (hχ : χ.Pos) {c : Matrix d J ℝ}
    {y : d → ℝ} (hy : LinearIndependent ℚ (y ᵥ* c)) {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳)
    (h𝒳c : IsPreconnected 𝒳) (hpos : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * c) t j)
    {𝒱 : Set (T × J → ℝ)} (h𝒱 : IsPreconnected 𝒱) (h1 : (fun _ => 1) ∈ 𝒱) {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒯 : ℝ × Matrix T d ℝ × (T × J → ℝ) → V →ₗ[ℝ] E}
    (h𝒯 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ 𝒱))
    (hinj : ∃ h ∈ 𝒳, ∃ ς ∈ 𝒱, Function.Injective (𝒯 (1, h, ς))) :
    ∀ᶠ lam : ℝ in atTop, ∃ h ∈ 𝒳,
      Function.Injective (𝒯 (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * c) i.1 i.2))) := by
  classical
  obtain ⟨h₁, hh₁, ς₁, hς₁, hi⟩ := hinj
  obtain ⟨L, hL⟩ := (𝒯 (1, h₁, ς₁)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let b := Module.finBasis ℝ V
  let Δ : ℝ × Matrix T d ℝ × (T × J → ℝ) → ℝ := fun p => (LinearMap.toMatrix b b (L ∘ₗ 𝒯 p)).det
  have hΔ : AnalyticOnNhd ℝ Δ (Set.univ ×ˢ 𝒳 ×ˢ 𝒱) := by
    have h2 : ∀ i j, AnalyticOnNhd ℝ (fun p => LinearMap.toMatrix b b (L ∘ₗ 𝒯 p) i j)
        (Set.univ ×ˢ 𝒳 ×ˢ 𝒱) := by
      intro i j
      have h3 : (fun p => LinearMap.toMatrix b b (L ∘ₗ 𝒯 p) i j)
          = fun p => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ L) (𝒯 p (b j)) :=
        funext fun p => by
          rw [LinearMap.toMatrix_apply]
          rfl
      rw [h3]
      exact fun p hp => (ContinuousLinearMap.analyticAt _ _).comp (h𝒯 (b j) p hp)
    show AnalyticOnNhd ℝ (fun p => (LinearMap.toMatrix b b (L ∘ₗ 𝒯 p)).det) _
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => h2 _ _)
  have hΔ₁ : Δ (1, h₁, ς₁) = 1 := by
    show (LinearMap.toMatrix b b (L ∘ₗ 𝒯 (1, h₁, ς₁))).det = 1
    rw [hL, LinearMap.toMatrix_id, Matrix.det_one]
  have hΔi : ∀ p, Δ p ≠ 0 → Function.Injective (𝒯 p) := by
    intro p hp
    have h2 : IsUnit (LinearMap.det (L ∘ₗ 𝒯 p)) := by
      rw [isUnit_iff_ne_zero, ← LinearMap.det_toMatrix b]
      exact hp
    have h3 : LinearMap.ker (L ∘ₗ 𝒯 p) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearEquiv.ofIsUnitDet (f := L ∘ₗ 𝒯 p) (v := b) (v' := b) (by
        rw [LinearMap.det_toMatrix]
        exact h2)).injective
    exact fun x y hxy => LinearMap.ker_eq_bot.1 h3 (congrArg L hxy)
  -- Lemma 6 (b) for the multiplication with the determinant
  have h2 := eventually_finrank_le_of_gates hχ hy h𝒳 h𝒳c ⟨h₁, hh₁⟩ hpos h𝒱 h1
    (𝒯 := fun p => Δ p • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      fun x p hp => (hΔ p hp).fun_smul analyticAt_const
  have h3 : (⨅ p : (𝒳 ×ˢ 𝒱 : Set (Matrix T d ℝ × (T × J → ℝ))),
      LinearMap.ker (Δ (1, p) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) : Submodule ℝ ℝ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h4 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h₁, ς₁), hh₁, hς₁⟩)
    have h5 : Δ (1, h₁, ς₁) * x = 0 := h4
    rwa [hΔ₁, one_mul] at h5
  filter_upwards [h2] with lam hlam
  rw [h3, finrank_bot] at hlam
  by_contra hall
  push Not at hall
  -- otherwise all determinants vanish, and the common kernel is not zero
  have h4 : (⨅ h : 𝒳, LinearMap.ker (Δ (lam⁻¹, h, fun i =>
      Real.sigmoid (lam * (χ.map (h : Matrix T d ℝ) * c) i.1 i.2)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :
        Submodule ℝ ℝ) = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun x => (Submodule.mem_iInf _).2 fun h =>
      LinearMap.mem_ker.2 ?_
    have h5 : Δ (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map (h : Matrix T d ℝ) * c) i.1 i.2)) = 0 := by
      by_contra h6
      exact hall h h.2 (hΔi _ h6)
    rw [h5, zero_smul]
    rfl
  rw [h4, finrank_top, Module.finrank_self] at hlam
  exact absurd hlam (by norm_num)

section Regular

variable {K : Core T J} {G : Gate J} {a : Act} {m : ℝ → (J → ℝ) → J → ℝ} {χ : Normalization}
  {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ} {r : Rest T d}

/-- **The derivative of the output in the hidden state, times `μ`,** as a function of `p = (μ, h,
ς)`. -/
noncomputable def regularMap (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ)
    (χ : Normalization) (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (r : Rest T d)
    (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) : Matrix T d ℝ →ₗ[ℝ] r.Y :=
  (stepMap K G a m χ θ φ Ω r p).comp
    ((fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1).toLinearMap.prod 0)

/-- It is analytic in `p`. -/
theorem analyticAt_regularMap (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m) (hr : r.Analytic)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hp : p.1 ≠ 0 ∨ ∀ t j, stepNum K G a χ θ φ p t j ≠ 0) (x : Matrix T d ℝ) :
    AnalyticAt ℝ (fun p => regularMap K G a m χ θ φ Ω r p x) p :=
  analyticAt_stepMap hχ hK hm hr hp (w := fun p =>
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 x)
      (analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _))
        (analyticAt_fst.comp analyticAt_snd) analyticAt_const) 0 0

/-- A generic property holds somewhere in every open set that is not empty. -/
theorem exists_mem_open_of_generically {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P → Prop} (h : Generically Q) {U : Set P} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, Q x := by
  obtain ⟨g, hg, ⟨x₀, hx₀⟩, hgQ⟩ := h
  obtain ⟨x₁, hx₁⟩ := hne
  by_contra hall
  push Not at hall
  refine hx₀ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₁) (Filter.eventually_of_mem (hU.mem_nhds hx₁) fun x hx => ?_) (Set.mem_univ x₀))
  by_contra h1
  exact hall x hx (hgQ x h1)

/-- **The motion of the output of a layer with free numbers** when only its input moves. -/
noncomputable def pushMap (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ)
    (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ where
  toFun w := rowsMove (m 1) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς (w, 0)) * Ω
  map_add' w w' := by
    have h1 : ((w + w', 0) : Matrix T d ℝ × (K.Wt d × G.Wt d)) = (w, 0) + (w', 0) :=
      Prod.ext rfl (add_zero _).symm
    rw [h1, map_add, map_add, Matrix.add_mul]
  map_smul' c w := by
    have h1 : ((c • w, 0) : Matrix T d ℝ × (K.Wt d × G.Wt d)) = c • (w, 0) :=
      Prod.ext rfl (smul_zero _).symm
    rw [h1, map_smul, map_smul, Matrix.smul_mul, RingHom.id_apply]

/-- It is analytic in the input and in the numbers. -/
theorem analyticAt_pushMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}
    (hK : K.Analytic) (hm : RowMap m) {v : P → Matrix T d ℝ} {ς : P → T × J → ℝ}
    (hv : AnalyticAt ℝ v x₀) (hς : AnalyticAt ℝ ς x₀) (w : Matrix T d ℝ) :
    AnalyticAt ℝ (fun x => pushMap K G a m θ φ Ω (v x) (ς x) w) x₀ :=
  analyticAt_matrix_mul (analyticAt_rowsMove (μ := fun _ : P => (1 : ℝ))
    (fun _ => hm.analyticAt _ _ (Or.inl one_ne_zero)) analyticAt_const
      (analyticAt_gatedVal hK hv hς)
        (analyticAt_gatedMove hK analyticAt_const hv hς analyticAt_const 0)) analyticAt_const

/-- **(G1) with free numbers:** for some hidden state and some positive numbers of the gates the
derivative of the output in the hidden state is injective. -/
theorem GoodWeights.exists_injective {s₁ s₂ : ℕ} (hg : GoodWeights K G a m θ φ Ω s₁ s₂)
    (hχ : χ.Pos) (hK : K.Analytic) (hm : RowMap m) (hr : r.Analytic) (hreg : r.Regular)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0) :
    ∃ h ∈ 𝒳, ∃ ς ∈ {ς : T × J → ℝ | ∀ i, 0 < ς i},
      Function.Injective (regularMap K G a m χ θ φ Ω r (1, h, ς)) := by
  obtain ⟨v₀, ς₀, hv₀⟩ := hg.push
  -- at the numbers `ς₀` the motion of the output is injective for some hidden state in `𝒳`
  obtain ⟨g, hga, ⟨v₁, hv₁⟩, hgi⟩ := generically_injective (P := Matrix T d ℝ)
    (fun v => pushMap K G a m θ φ Ω v ς₀)
    (fun w v _ => analyticAt_pushMap hK hm analyticAt_id analyticAt_const w) (p₀ := v₀) hv₀
  obtain ⟨h, hh, hgh⟩ : ∃ h ∈ 𝒳, g (χ.map h) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv₁ (eq_zero_of_nhd hχ hga h𝒳 hne hall v₁)
  -- at this state it is injective for generic numbers
  have h1 := generically_injective (P := T × J → ℝ) (fun ς => pushMap K G a m θ φ Ω (χ.map h) ς)
    (fun w ς _ => analyticAt_pushMap hK hm analyticAt_const analyticAt_id w) (p₀ := ς₀)
      (hgi _ hgh)
  -- so is the derivative of the later part of the network, as the gated numbers take all values
  have h2 : Generically fun ς : T × J → ℝ => Function.Injective
      (fderiv ℝ r.B (onRows (m 1) (gatedVal K G a θ φ (χ.map h) ς) * Ω)) := by
    obtain ⟨g', hg'a, ⟨F₀, hF₀⟩, hg'i⟩ := generically_injective_after (T := T) hr hreg hm hg.onto
    obtain ⟨ς₁, hς₁, -⟩ := exists_numbers (a := a) (fun t j => (hz h hh t j).ne')
      (fun t j => hp h hh (t, j)) F₀
    refine ⟨fun ς => g' (gatedVal K G a θ φ (χ.map h) ς), fun ς _ => ?_, ⟨ς₁, ?_⟩,
      fun ς hς => hg'i _ hς⟩
    · exact (hg'a _ (Set.mem_univ _)).comp_of_eq
        (analyticAt_gatedVal hK analyticAt_const analyticAt_id) rfl
    · show g' (gatedVal K G a θ φ (χ.map h) ς₁) ≠ 0
      rw [hς₁]
      exact hF₀
  have h3 : IsOpen {ς : T × J → ℝ | ∀ i, 0 < ς i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨ς, hς, hi1, hi2⟩ := exists_mem_open_of_generically (h1.and h2) h3
    ⟨fun _ => 1, fun _ => one_pos⟩
  refine ⟨h, hh, ς, hς, ?_⟩
  have h4 : ∀ x, regularMap K G a m χ θ φ Ω r (1, h, ς) x
      = fderiv ℝ r.B (onRows (m 1) (gatedVal K G a θ φ (χ.map h) ς) * Ω)
        (pushMap K G a m θ φ Ω (χ.map h) ς
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h x)) := by
    intro x
    show fderiv ℝ r.B _ (_ + (1 : ℝ) • (_ * (0 : Matrix J d ℝ))) + (1 : ℝ) • r.R _ 0 = _
    rw [Matrix.mul_zero, smul_zero, add_zero, map_zero, smul_zero, add_zero]
    rfl
  intro x x' hxx
  rw [h4, h4] at hxx
  exact injective_fderiv_map hχ h (hi1 (hi2 hxx))

end Regular

end LinearHybrid
