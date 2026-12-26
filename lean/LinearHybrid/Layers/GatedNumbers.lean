import LinearHybrid.General.Chained
import LinearHybrid.General.GenericKernel
import LinearHybrid.General.Tangent
import LinearHybrid.Layers.OutputGates
import LinearHybrid.Layers.RowMap

/-!
# The numbers behind the output gates, and their motions

Paper, proof of Lemma 7, "The output gates": `f_j = g_j p_j`, where the gate `g_j` has an argument
`z_j`, linear in `v_t`, and equation (7): `ḟ_j = ξ_j f_j - ψ_j f_j²`, with

* `ξ_j = ṗ_j/p_j + ż_j + ż_j/z_j` and `ψ_j = ż_j/(z_j p_j)` for a SiLU,
* `ξ_j = ṗ_j/p_j + ż_j` and `ψ_j = ż_j/p_j` for a sigmoid.

"Through the numbers of the gates the `f_j` take all real values, whatever `v` and the numbers of
the memory are, and `ξ_j` and `ψ_j` depend only on the latter."

* `gatedVal`, `gatedMove`: the numbers `f` and their motions, for arguments `λ z` of the gates, as
  functions of `μ = 1/λ`, of the input and of the numbers `ς` of the gates.
* `exists_numbers`: the numbers `f` take all values, and equation (7).
* `analyticAt_gatedVal`, `analyticAt_gatedMove`: both are analytic.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### One gate -/

namespace Act

/-- The coefficient of `ż f` in equation (7). -/
noncomputable def lin : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => 1 + z⁻¹

/-- The coefficient of `-ż f²/p` in equation (7). -/
noncomputable def quad : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => z⁻¹

theorem quad_ne_zero (a : Act) {z : ℝ} (hz : z ≠ 0) : a.quad z ≠ 0 := by
  cases a
  · exact one_ne_zero
  · exact inv_ne_zero hz

/-- **Equation (7) for one gate:** the number `f = g p` takes every value, and its motion is `ξ f -
ψ f²`, with `ξ` and `ψ` that do not depend on the number `ς` of the gate. -/
theorem exists_number (a : Act) {z p : ℝ} (hz : z ≠ 0) (hp : p ≠ 0) (f : ℝ) :
    ∃ s, a.level z s * p = f ∧ ∀ z' p', a.slope 1 z s * (z' * p) + 1 * (a.level z s * p')
      = (p' / p + z' * a.lin z) * f - z' * a.quad z / p * f ^ 2 := by
  cases a with
  | sigmoid =>
    refine ⟨f / p, div_mul_cancel₀ f hp, fun z' p' => ?_⟩
    simp only [slope, level, lin, quad]
    field_simp
    ring
  | silu =>
    refine ⟨f / (z * p), ?_, fun z' p' => ?_⟩
    · simp only [level]
      field_simp
    · simp only [slope, level, lin, quad]
      field_simp
      ring

end Act

/-! ### All gates of a layer -/

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

section Defs

variable (K : Core T J) (G : Gate J) (a : Act) (θ : K.Wt d) (φ : G.Wt d)

/-- **The gated numbers** `f_tj = g_tj p_tj`, times `a.unit μ`. The arguments of the gates are `z /
μ` with `z = v c` for the columns `c` of the gates at the weights `φ`, and their numbers are `ς`. -/
noncomputable def gatedVal (v : Matrix T d ℝ) (ς : T × J → ℝ) : Matrix T J ℝ := Matrix.of fun t j =>
  a.level ((v * G.col φ) t j) (ς (t, j)) * K.val θ v t j

/-- **The motions of the gated numbers,** times `μ`, when the input moves by `x.1`, the weights of
the core by `x.2.1`, and the columns of the gates like `1/μ` times those at the weights `φ` moving
along `x.2.2`. -/
noncomputable def gatedMove (μ : ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ) :
    (Matrix T d ℝ × (K.Wt d × G.Wt d)) →ₗ[ℝ] Matrix T J ℝ where
  toFun x := Matrix.of fun t j =>
    a.slope μ ((v * G.col φ) t j) (ς (t, j))
        * ((x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * K.val θ v t j)
      + μ * (a.level ((v * G.col φ) t j) (ς (t, j))
        * (fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j)
  map_add' x y := by
    funext t j
    simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, map_add,
      Matrix.mul_add, Matrix.add_mul]
    ring
  map_smul' c x := by
    funext t j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd,
      map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, RingHom.id_apply]
    ring

variable {K G a θ φ}

omit [Fintype T] [Fintype J] in
/-- The entries of `gatedMove`. -/
theorem gatedMove_apply (μ : ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ)
    (x : Matrix T d ℝ × (K.Wt d × G.Wt d)) (t : T) (j : J) :
    gatedMove K G a θ φ μ v ς x t j = a.slope μ ((v * G.col φ) t j) (ς (t, j))
        * ((x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * K.val θ v t j)
      + μ * (a.level ((v * G.col φ) t j) (ς (t, j))
        * (fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j) :=
  rfl

omit [Fintype T] [Fintype J] in
/-- **The gated numbers take all values, and equation (7),** at inputs where neither the arguments
of the gates nor the numbers `p` vanish. -/
theorem exists_numbers {v : Matrix T d ℝ} (hz : ∀ t j, (v * G.col φ) t j ≠ 0)
    (hp : ∀ t j, K.val θ v t j ≠ 0) (F : Matrix T J ℝ) :
    ∃ ς, gatedVal K G a θ φ v ς = F ∧ ∀ x t j, gatedMove K G a θ φ 1 v ς x t j
      = ((fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j / K.val θ v t j
          + (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * a.lin ((v * G.col φ) t j)) * F t j
        - (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * a.quad ((v * G.col φ) t j) / K.val θ v t j
          * F t j ^ 2 := by
  choose s hs hs' using fun t j => a.exists_number (hz t j) (hp t j) (F t j)
  exact ⟨fun i => s i.1 i.2, funext fun t => funext fun j => hs t j, fun x t j => hs' t j _ _⟩

end Defs

/-! ### Both are analytic -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

variable {K : Core T J} {G : Gate J} {a : Act} {θ : K.Wt d} {φ : G.Wt d} {μ : P → ℝ}
  {v w : P → Matrix T d ℝ} {ς : P → T × J → ℝ}

omit [Fintype J] in
/-- The arguments of the gates are analytic. -/
private theorem analyticAt_arg (c : Matrix d J ℝ) (hv : AnalyticAt ℝ v x₀) (t : T) (j : J) :
    AnalyticAt ℝ (fun x => (v x * c) t j) x₀ :=
  analyticAt_mul_apply (fun l => analyticAt_entry hv t l) fun _ => analyticAt_const

/-- The gated numbers are analytic. -/
theorem analyticAt_gatedVal (hK : K.Analytic) (hv : AnalyticAt ℝ v x₀) (hς : AnalyticAt ℝ ς x₀) :
    AnalyticAt ℝ (fun x => gatedVal K G a θ φ (v x) (ς x)) x₀ :=
  analyticAt_matrix fun t j => (a.analyticAt_level (analyticAt_arg _ hv t j)
    (analyticAt_pi_iff.1 hς (t, j))).fun_mul
      (analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq hv rfl) t j)

/-- The motions of the gated numbers are analytic. -/
theorem analyticAt_gatedMove (hK : K.Analytic) (hμ : AnalyticAt ℝ μ x₀) (hv : AnalyticAt ℝ v x₀)
    (hς : AnalyticAt ℝ ς x₀) (hw : AnalyticAt ℝ w x₀) (η : K.Wt d × G.Wt d) :
    AnalyticAt ℝ (fun x => gatedMove K G a θ φ (μ x) (v x) (ς x) (w x, η)) x₀ := by
  refine analyticAt_matrix fun t j => ?_
  have h1 : AnalyticAt ℝ (fun x => fderiv ℝ (K.val θ) (v x) (w x)) x₀ :=
    analyticAt_fderiv_apply (hK.val_right θ _ (Set.mem_univ _)) hv hw
  have h2 : AnalyticAt ℝ (fun x => K.dot θ (v x) η.1) x₀ :=
    (hK.dot θ η.1 _ (Set.mem_univ _)).comp_of_eq hv rfl
  have h3 : AnalyticAt ℝ (fun x => (fderiv ℝ (K.val θ) (v x) (w x) + K.dot θ (v x) η.1) t j) x₀ :=
    analyticAt_entry (h1.fun_add h2) t j
  have h4 : AnalyticAt ℝ (fun x => (w x * G.col φ + v x * G.dotCol φ η.2) t j) x₀ :=
    (analyticAt_arg (G.col φ) hw t j).fun_add (analyticAt_arg (G.dotCol φ η.2) hv t j)
  have h5 : AnalyticAt ℝ (fun x => K.val θ (v x) t j) x₀ :=
    analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq hv rfl) t j
  have hz := analyticAt_arg (G.col φ) hv t j
  have hs : AnalyticAt ℝ (fun x => ς x (t, j)) x₀ := analyticAt_pi_iff.1 hς (t, j)
  have h6 := ((a.analyticAt_slope hμ hz hs).fun_mul (h4.fun_mul h5)).fun_add
    (hμ.fun_mul ((a.analyticAt_level hz hs).fun_mul h3))
  simp only [gatedMove_apply]
  exact h6

end Analytic

end LinearHybrid
