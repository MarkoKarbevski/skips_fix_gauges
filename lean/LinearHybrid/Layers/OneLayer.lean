import LinearHybrid.Layers.GatedForm
import LinearHybrid.Layers.GoodWeights

/-!
# Lemma 7: one layer with free numbers

Paper, Lemma 7 (One layer): "For almost all weights of a new layer the following holds for free
numbers. Suppose that the output `y = 𝓛(v; ς)` determines its motion: for almost all `v` and `ς`,
`ẏ` is a function of `y`. Then `Z ∈ 𝔤`, and up to a direction of the layer symmetries, every matrix
or column `W` that acts on `v` moves by `-Z W`, `W_O` moves by `W_O Z'` with a `d × d` matrix `Z'`,
and no other parameter moves. In particular `ẏ = y Z'`."

Here `v` moves as in equation (6), `v̇ = tangent χ Z v`. Only the numbers of the output gates are
free, and the memory has its true numbers. In the paper the numbers of the memory are free as well.
So the hypothesis is asked, and `ẏ = y Z'` is stated, at fewer numbers than in the paper. The
hypothesis of the paper implies the one here, by a step that is not formalized: where no argument of
a gate and no number `p` vanishes, the output is a submersion in the numbers of the gates, so a
motion that is a function of the output for almost all numbers is one for all numbers there. The
proofs of Theorems 3 and 4 in the paper need the lemma only in the form here.

* `FreeLayer`: the output `𝓛(v; ς)` of a layer at any numbers `ς` of its output gates and its
  motion, and the direction of a change of basis; `FreeLayer.Extends`: at the true numbers they are
  the output of the layer and its motion.
* `gatedFree`, `gatedNormFree`: the two kinds of new layers.
* `FreeLayer.OneLayer`: the statement of Lemma 7 at given weights.
* `gated_oneLayer`, `gatedNorm_oneLayer`: **Lemma 7** for the two kinds of layers, at generic
  weights.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-- **A layer with free numbers of its output gates.** There is one number for every token of `T`
and every gate of `J`.

* `num q v`: the true numbers at the weights `q` and the input `v`;
* `out q v ς`: the output `𝓛(v; ς)`;
* `move q v ς w η`: its motion when the input moves by `w` and the weights along `η`;
* `follow q Z Z'`: the direction of the weights along which every matrix or column `W` that acts on
  `v` moves by `-Z W`, `W_O` moves by `W_O Z'`, and no other parameter moves. -/
structure FreeLayer (s : LayerSpec T d) where
  J : Type
  [fintypeJ : Fintype J]
  num : s.Wt → Matrix T d ℝ → T × J → ℝ
  out : s.Wt → Matrix T d ℝ → (T × J → ℝ) → Matrix T d ℝ
  move : s.Wt → Matrix T d ℝ → (T × J → ℝ) → Matrix T d ℝ → s.Wt → Matrix T d ℝ
  follow : s.Wt → Matrix d d ℝ → Matrix d d ℝ → s.Wt

attribute [instance] FreeLayer.fintypeJ

namespace FreeLayer

variable {s : LayerSpec T d}

/-- **At the true numbers** the output and its motion are those of the layer. -/
structure Extends (P : FreeLayer s) : Prop where
  out_num : ∀ q v, P.out q v (P.num q v) = s.out q v
  move_num : ∀ q v w η, P.move q v (P.num q v) w η
    = fderiv ℝ (s.out q) v w + fderiv ℝ (fun q' => s.out q' v) q η

/-- **The statement of Lemma 7 at the weights `q`,** for a measure `ν` on the inputs `v` and the
numbers `ς`. If for almost all `v` and `ς` the motion of the output is a function `g` of the output,
then `Z ∈ 𝔤`, the direction `η` of the weights is that of a change of basis, `follow q Z Z'`, up to
a direction `η₀` along which the layer does not move, and the output moves by `y Z'` at all inputs
and all numbers. -/
def OneLayer (P : FreeLayer s) (χ : Normalization) (ν : Measure (Matrix T d ℝ × (T × P.J → ℝ)))
    (q : s.Wt) : Prop :=
  ∀ (Z : Matrix d d ℝ) (η : s.Wt) (g : Matrix T d ℝ → Matrix T d ℝ),
    (∀ᵐ x ∂ν, P.move q x.1 x.2 (tangent χ Z x.1) η = g (P.out q x.1 x.2)) →
    Z ∈ χ.lie d ∧ ∃ (Z' : Matrix d d ℝ) (η₀ : s.Wt),
      (∀ v, fderiv ℝ (fun q' => s.out q' v) q η₀ = 0) ∧ η = P.follow q Z Z' + η₀
        ∧ ∀ v ς, P.move q v ς (tangent χ Z v) η = P.out q v ς * Z'

end FreeLayer

variable {J : Type} [Fintype J]

/-- The matrix `Ω` with its row `j` multiplied by `γ j`. -/
def scaleRows (γ : J → ℝ) (Ω : Matrix J d ℝ) : Matrix J d ℝ := Matrix.of fun j i => γ j * Ω j i

section Defs

variable (K : Core T J) (G : Gate J) (a : Act) (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ)
  (v : Matrix T d ℝ) (ς : T × J → ℝ)

/-- **The output `y_t = (g_t ⊙ p_t) W_O` at the numbers `ς`.** The gate with the argument `z` is `ς`
for a sigmoid and `z ς` for a SiLU, equation (5). -/
noncomputable def gatedOut : Matrix T d ℝ := gatedVal K G a θ φ v ς * Ω

/-- **Its motion** when the input moves by `w`, the weights of the core and of the gates along `η`,
and `W_O` along `Ω'`. The numbers move by `ς̇ = ς (1 - ς) ż`, equation (5). -/
noncomputable def gatedOutMove (w : Matrix T d ℝ) (η : K.Wt d × G.Wt d) (Ω' : Matrix J d ℝ) :
    Matrix T d ℝ :=
  gatedMove K G a θ φ 1 v ς (w, η) * Ω + gatedVal K G a θ φ v ς * Ω'

variable {B : Type} [DecidableEq B] (grp : J → B) (ε : B → ℝ) (γ : J → ℝ)

/-- **The output `y_t = (γ ⊙ N(g_t ⊙ o_t)) W_O` at the numbers `ς`.** -/
noncomputable def normOut : Matrix T d ℝ :=
  onRows (rmsGroups grp ε) (gatedVal K G a θ φ v ς) * scaleRows γ Ω

/-- **Its motion,** when the gains move along `γ'` as well. -/
noncomputable def normOutMove (w : Matrix T d ℝ) (η : K.Wt d × G.Wt d) (γ' : J → ℝ)
    (Ω' : Matrix J d ℝ) : Matrix T d ℝ :=
  rowsMove (rmsGroups grp ε) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς (w, η))
      * scaleRows γ Ω
    + onRows (rmsGroups grp ε) (gatedVal K G a θ φ v ς) * (scaleRows γ' Ω + scaleRows γ Ω')

end Defs

/-- **The layers with `f_t = g_t ⊙ p_t`.** -/
noncomputable def gatedFree (K : Core T J) (G : Gate J) (a : Act) :
    FreeLayer (gated (d := d) K G a) where
  J := J
  num q v := fun i => Real.sigmoid ((v * G.col q.1.2) i.1 i.2)
  out q v ς := gatedOut K G a q.1.1 q.1.2 q.2 v ς
  move q v ς w η := gatedOutMove K G a q.1.1 q.1.2 q.2 v ς w η.1 η.2
  follow q Z Z' := (((-(Z * q.1.1.1), 0), (-(Z * q.1.2.1), 0)), q.2 * Z')

/-- **The layers with `f_t = γ ⊙ N(g_t ⊙ o_t)`,** as Mamba-2. -/
noncomputable def gatedNormFree {B : Type} [DecidableEq B] (K : Core T J) (G : Gate J) (a : Act)
    (grp : J → B) (ε : B → ℝ) : FreeLayer (gatedNorm (d := d) K G a grp ε) where
  J := J
  num q v := fun i => Real.sigmoid ((v * G.col q.1.1.2) i.1 i.2)
  out q v ς := normOut K G a q.1.1.1 q.1.1.2 q.2 v ς grp ε q.1.2
  move q v ς w η := normOutMove K G a q.1.1.1 q.1.1.2 q.2 v ς grp ε q.1.2 w η.1.1 η.1.2 η.2
  follow q Z Z' := ((((-(Z * q.1.1.1.1), 0), (-(Z * q.1.1.2.1), 0)), 0), q.2 * Z')

variable {K : Core T J} {G : Gate J} {a : Act}

/-! ### The layer at the true numbers of its output gates -/

section TrueNumbers

/-- At its true number `σ(z)` the value of an output gate is `a(z)`. -/
private theorem level_sigmoid (a : Act) (z : ℝ) : a.level z (Real.sigmoid z) = a.fn z := by
  have h := a.unit_mul_fn one_ne_zero z
  rw [a.unit_one, inv_one, one_mul, one_mul] at h
  exact h.symm

/-- The true numbers `σ(z)` of the output gates. -/
private noncomputable def trueNum (G : Gate J) (φ : G.Wt d) (v : Matrix T d ℝ) : T × J → ℝ :=
  fun i => Real.sigmoid ((v * G.col φ) i.1 i.2)

/-- **The motion of the output of a layer at the true numbers,** `∑_j m(F)_j c_j` with the gated
numbers `F` and numbers `c_j` that move as well. -/
private theorem hasDerivAt_lineSum_one (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    {m : ℝ → (J → ℝ) → J → ℝ} (hm : RowMap m) (θ θ' : K.Wt d) (φ φ' : G.Wt d) (v w : Matrix T d ℝ)
    (t : T) {c : ℝ → J → ℝ} {c' : J → ℝ} (hc : ∀ j, HasDerivAt (fun ρ => c ρ j) (c' j) 0) :
    HasDerivAt (fun ρ : ℝ => ∑ j, m 1 (fun l => a.fn (((v + ρ • w) * G.col (φ + ρ • φ')) t l)
        * K.val (θ + ρ • θ') (v + ρ • w) t l) j * c ρ j)
      (∑ j, (rowsMove (m 1) (gatedVal K G a θ φ v (trueNum G φ v))
            (gatedMove K G a θ φ 1 v (trueNum G φ v) (w, (θ', φ'))) t j * c 0 j
          + onRows (m 1) (gatedVal K G a θ φ v (trueNum G φ v)) t j * c' j)) 0 := by
  have h := hasDerivAt_lineSum (a := a) hK hG hm one_pos θ θ' φ φ' v w t hc
  have e1 : trueNumbers G 1 φ v = trueNum G φ v := funext fun i => by
    show Real.sigmoid (1 * _) = Real.sigmoid _
    rw [one_mul]
  have e2 : shrink G 1 φ' = φ' := Prod.ext (by
    show (1 : ℝ)⁻¹ • φ'.1 = φ'.1
    rw [inv_one, one_smul]) rfl
  have e3 : G.grow 1 φ = φ := Prod.ext (one_smul ℝ φ.1) rfl
  have e4 : ∀ ρ, lineNumber K G a 1 θ θ' φ φ' v w t ρ = fun l =>
      a.fn (((v + ρ • w) * G.col (φ + ρ • φ')) t l) * K.val (θ + ρ • θ') (v + ρ • w) t l := by
    intro ρ
    funext l
    show a.unit 1⁻¹ * (a.fn (((v + ρ • w) * G.col (G.grow 1 φ + ρ • φ')) t l) * _) = _
    rw [inv_one, a.unit_one, one_mul, e3]
  simp only [e1, e2, e4, inv_one, one_mul] at h
  exact h

/-- A layer with a normalization after the gate is analytic in its weights and its input. -/
private theorem gatedNorm_analytic₁ {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hε : ∀ b, 0 < ε b) :
    AnalyticOnNhd ℝ (fun x : (gatedNorm (d := d) K G a grp ε).Wt × Matrix T d ℝ =>
      (gatedNorm K G a grp ε).out x.1 x.2) Set.univ := by
  suffices h : AnalyticOnNhd ℝ
      (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
        (Matrix.of fun t i => ∑ j, x.1.1.2 j * rmsGroups grp ε (fun l =>
          a.fn ((x.2 * G.col x.1.1.1.2) t l) * K.val x.1.1.1.1 x.2 t l) j * x.1.2 j i :
            Matrix T d ℝ)) Set.univ from h
  intro x _
  have h0 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1) x := analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h1 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1.1) x := analyticAt_fst.comp h0
  have h2 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1.2) x := analyticAt_snd.comp h0
  have h3 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.2) x := analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h4 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.2) x := analyticAt_snd.comp analyticAt_fst
  have h5 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      K.val x.1.1.1.1 x.2) x :=
    (hK.val (x.1.1.1.1, x.2) (Set.mem_univ _)).comp_of_eq
      (f := fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
        (x.1.1.1.1, x.2)) (h1.prod analyticAt_snd) rfl
  have h6 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      G.col x.1.1.1.2) x := (Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq h2 rfl
  refine analyticAt_matrix fun t i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine ((analyticAt_pi_iff.1 h3 j).fun_mul (analyticAt_rmsGroups grp hε (fun l => ?_) j)).fun_mul
    (analyticAt_entry h4 j i)
  exact (analyticAt_act a (analyticAt_mul_apply (fun k => analyticAt_entry analyticAt_snd t k)
    fun k => analyticAt_entry h6 k l)).fun_mul (analyticAt_entry h5 t l)

omit [Fintype J] in
/-- For `μ = 1` the constants of the RMSNorm of `rowMap_rmsGroups` are `ε`. -/
private theorem unit_one_sq {B : Type} (a : Act) (ε : B → ℝ) : (fun b => ε b * a.unit 1 ^ 2) = ε :=
  funext fun b => by rw [a.unit_one, one_pow, mul_one]

end TrueNumbers

/-! ### Lemma 7 for a layer `M(F) W` -/

section Measure

-- the topology of the matrices is that of their norm
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- The measurable sets of matrices are the Borel sets for the norm. -/
private theorem borelSpace_matrix : BorelSpace (Matrix T J ℝ) :=
  inferInstanceAs (BorelSpace (T → J → ℝ))

/-- Closed balls of matrices are compact. -/
private theorem properSpace_matrix : ProperSpace (Matrix T J ℝ) := FiniteDimensional.proper ℝ _

attribute [local instance] borelSpace_matrix properSpace_matrix

/-- **From a product to its factors:** what holds almost everywhere for a Haar measure on a product
holds, for almost all first parts, for almost all second parts. -/
private theorem ae_ae_of_ae {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ν : Measure (E × F)} [ν.IsAddHaarMeasure] {P : E × F → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ v ∂(Measure.addHaar : Measure E), ∀ᵐ ς ∂(Measure.addHaar : Measure F), P (v, ς) := by
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have _ : ProperSpace F := FiniteDimensional.proper ℝ F
  have h1 : ((Measure.addHaar : Measure E).prod (Measure.addHaar : Measure F)) ≪ ν :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ ν
  exact Measure.ae_ae_of_ae_prod (h1.ae_le h)

/-- **Null sets of the numbers `ς` and of the numbers `c ς`,** for factors `c` that are not zero. -/
private theorem ae_scaled {c : T → J → ℝ} (hc : ∀ t j, c t j ≠ 0) {Q : (T × J → ℝ) → Prop}
    (h : ∀ᵐ ς ∂(Measure.addHaar : Measure (T × J → ℝ)), Q ς) :
    ∀ᵐ F ∂(Measure.addHaar : Measure (Matrix T J ℝ)), Q fun i => (c i.1 i.2)⁻¹ * F i.1 i.2 := by
  let e₀ : (T × J → ℝ) ≃ₗ[ℝ] Matrix T J ℝ :=
    { toFun := fun ς => Matrix.of fun t j => c t j * ς (t, j)
      invFun := fun F i => (c i.1 i.2)⁻¹ * F i.1 i.2
      map_add' := fun ς ς' => Matrix.ext fun t j => mul_add _ _ _
      map_smul' := fun r ς => Matrix.ext fun t j => mul_left_comm _ _ _
      left_inv := fun ς => funext fun i => inv_mul_cancel_left₀ (hc i.1 i.2) _
      right_inv := fun F => Matrix.ext fun t j => mul_inv_cancel_left₀ (hc t j) _ }
  let e : (T × J → ℝ) ≃L[ℝ] Matrix T J ℝ := e₀.toContinuousLinearEquiv
  have h0 : (Measure.map e (Measure.addHaar : Measure (T × J → ℝ))).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map _
  have h1 : (Measure.addHaar : Measure (Matrix T J ℝ))
      ≪ Measure.map e (Measure.addHaar : Measure (T × J → ℝ)) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine h1.ae_le ((e.toHomeomorph.measurableEmbedding.ae_map_iff).2 ?_)
  filter_upwards [h] with ς hς
  have h2 : (fun i : T × J => (c i.1 i.2)⁻¹ * (e.toHomeomorph ς) i.1 i.2) = ς := e₀.left_inv ς
  rw [h2]
  exact hς

/-- Two continuous functions that agree almost everywhere agree everywhere. -/
private theorem eq_of_ae {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y] [T2Space Y]
    {f g : E → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂(Measure.addHaar : Measure E), f x = g x) (x : E) : f x = g x :=
  congrFun ((Continuous.ae_eq_iff_eq (Measure.addHaar : Measure E) hf hg).1 h) x


variable {θ : K.Wt d} {φ : G.Wt d}

/-- **Equation (7) for almost all gated numbers `F`:** what holds for almost all numbers `ς` of the
gates holds for almost all `F`, with the motion `ξ F - ψ F²`. -/
private theorem ae_gated {v : Matrix T d ℝ} (hz : ∀ t j, (v * G.col φ) t j ≠ 0)
    (hp : ∀ t j, K.val θ v t j ≠ 0) (x : Matrix T d ℝ × (K.Wt d × G.Wt d))
    {Q : Matrix T J ℝ → Matrix T J ℝ → Prop}
    (h : ∀ᵐ ς ∂(Measure.addHaar : Measure (T × J → ℝ)),
      Q (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς x)) :
    ∀ᵐ F ∂(Measure.addHaar : Measure (Matrix T J ℝ)), Q F (Matrix.of fun t j =>
      ((fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j / K.val θ v t j
          + (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * a.lin ((v * G.col φ) t j)) * F t j
        - (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * a.quad ((v * G.col φ) t j) / K.val θ v t j
          * F t j ^ 2) := by
  -- the gated numbers are multiples of the numbers of the gates
  have h0 : ∀ z s, a.level z s = a.level z 1 * s := by
    intro z s
    cases a
    · exact (one_mul s).symm
    · show z * s = z * 1 * s
      rw [mul_one]
  have hc : ∀ t j, a.level ((v * G.col φ) t j) 1 * K.val θ v t j ≠ 0 := fun t j =>
    mul_ne_zero (a.level_ne_zero (hz t j) one_ne_zero) (hp t j)
  filter_upwards [ae_scaled hc h] with F hF
  obtain ⟨ς, h1, h2⟩ := exists_numbers (a := a) hz hp F
  have h3 : (fun i : T × J => (a.level ((v * G.col φ) i.1 i.2) 1 * K.val θ v i.1 i.2)⁻¹
      * F i.1 i.2) = ς := by
    funext i
    have h4 : F i.1 i.2 = a.level ((v * G.col φ) i.1 i.2) (ς i) * K.val θ v i.1 i.2 := by
      rw [← h1]
      rfl
    rw [h4, h0 _ (ς i), mul_right_comm, inv_mul_cancel_left₀ (hc i.1 i.2)]
  rw [h3, h1] at hF
  have h5 := Matrix.ext fun t j => h2 x t j
  exact h5 ▸ hF

variable {m : ℝ → (J → ℝ) → J → ℝ} {W X : Matrix J d ℝ}

omit [Fintype T] [Fintype d] in
/-- **The comparison of the coefficients of `F` and `F²`:** rows with one entry that is not zero
suffice, as `W` has no zero row. -/
private theorem eq_zero_of_rowsMove (hm : RowMap m) (hW : ∀ j, W j ≠ 0) {ξ ψ : T → J → ℝ}
    (h : ∀ F : Matrix T J ℝ, rowsMove (m 1) F
      (Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2) * W = 0) : ξ = 0 ∧ ψ = 0 := by
  classical
  let F' : Matrix T J ℝ → Matrix T J ℝ := fun F =>
    Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2
  -- gated numbers with one entry `s` that is not zero
  have h2 : ∀ t j s, ξ t j * s - ψ t j * s ^ 2 = 0 := by
    intro t j s
    let F : Matrix T J ℝ := Matrix.of fun t' => if t' = t then Pi.single j s else 0
    have e1 : F t = Pi.single j s := ite_eq_left rfl
    have e2 : F' F t = Pi.single j (ξ t j * s - ψ t j * s ^ 2) := by
      funext l
      show ξ t l * F t l - ψ t l * F t l ^ 2 = _
      rw [e1]
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
        ring
    have h3 : (rowsMove (m 1) F (F' F) t) ᵥ* W = 0 := congrFun (h F) t
    rw [rowsMove_apply, e1, e2] at h3
    -- only the entry `j` of the motion is left
    have h5 : fderiv ℝ (m 1) (Pi.single j s) (Pi.single j (ξ t j * s - ψ t j * s ^ 2))
        = Pi.single j (fderiv ℝ (m 1) (Pi.single j s)
          (Pi.single j (ξ t j * s - ψ t j * s ^ 2)) j) := by
      funext l
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl]
        exact hm.single j s _ l hl
    rw [h5, single_vecMul] at h3
    have h6 := (smul_eq_zero.1 h3).resolve_right (hW j)
    rw [h6, Pi.single_zero] at h5
    have h8 := congrFun (hm.injective _ (h5.trans (map_zero _).symm)) j
    rwa [Pi.single_eq_same] at h8
  refine ⟨funext fun t => funext fun j => ?_, funext fun t => funext fun j => ?_⟩
  · have h3 := h2 t j 1
    have h4 := h2 t j (-1)
    show ξ t j = 0
    linarith
  · have h3 := h2 t j 1
    have h4 := h2 t j (-1)
    show ψ t j = 0
    linarith

/-- **The write:** if `M(F) X` is a function of `M(F) W` for almost all `F`, then `k W = 0` implies
`k X = 0`. -/
private theorem vecMul_eq_zero_of_ae [Nonempty T] (hm : RowMap m)
    {g : Matrix T d ℝ → Matrix T d ℝ}
    (h : ∀ᵐ F ∂(Measure.addHaar : Measure (Matrix T J ℝ)),
      onRows (m 1) F * X = g (onRows (m 1) F * W)) {k : J → ℝ} (hk : k ᵥ* W = 0) :
    k ᵥ* X = 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty T›
  set M : Matrix T J ℝ → Matrix T J ℝ := onRows (m 1) with hM
  set N : Set (Matrix T J ℝ) := {F | ¬ M F * X = g (M F * W)} with hN
  -- the image of the null set `N` is a null set
  have hMa : AnalyticOnNhd ℝ M Set.univ := hm.analyticOnNhd_onRows
  have h1 : (Measure.addHaar : Measure (Matrix T J ℝ)) (M '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (hMa.differentiableOn.mono (Set.subset_univ _)) (ae_iff.1 h)
  have h2 : ∀ᵐ Y ∂(Measure.addHaar : Measure (Matrix T J ℝ)), Y ∉ M '' N :=
    measure_eq_zero_iff_ae_notMem.1 h1
  -- the range of `M` is a neighbourhood of `M 0`
  have h3 : Set.range M ∈ 𝓝 (M 0) := by
    have e1 : HasStrictFDerivAt M (fderiv ℝ M (0 : Matrix T J ℝ)) 0 :=
      (hMa 0 (Set.mem_univ _)).hasStrictFDerivAt
    have e2 : Function.Surjective (fderiv ℝ M (0 : Matrix T J ℝ)) := by
      refine (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ M (0 : Matrix T J ℝ)).toLinearMap)).1 fun x y hxy => ?_
      refine hm.injective_rowsMove 0 ?_
      rw [← hm.fderiv_onRows, ← hm.fderiv_onRows]
      exact hxy
    rw [← e1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 e2)]
    exact Filter.range_mem_map
  -- a small multiple `k'` of the matrix with the row `k` at the token `t`
  let k₁ : Matrix T J ℝ := Matrix.of fun t' => if t' = t then k else 0
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, M 0 + s • k₁ ∈ interior (Set.range M) := by
    have e1 : ContinuousAt (fun s : ℝ => M 0 + s • k₁) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    refine e1.eventually_mem (isOpen_interior.mem_nhds ?_)
    rw [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.2 h3
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, M 0 + s • k₁ ∈ interior (Set.range M) ∧ s ≠ 0 :=
    ((h4.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  -- two outputs of the layer that differ by `k'`
  have h5 : ∀ᵐ Y ∂(Measure.addHaar : Measure (Matrix T J ℝ)), Y + s • k₁ ∉ M '' N :=
    (measurePreserving_add_right _ (s • k₁)).quasiMeasurePreserving.ae h2
  obtain ⟨Y, ⟨hY1, hY2⟩, hY3, hY4⟩ :=
    (Measure.dense_of_ae (h2.and h5)).exists_mem_open
      (isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add
        (continuous_const (y := s • k₁))))) ⟨M 0, mem_interior_iff_mem_nhds.2 h3, hs⟩
  have h6 : ∀ Y, Y ∈ Set.range M → Y ∉ M '' N → Y * X = g (Y * W) := by
    rintro _ ⟨F, rfl⟩ hF
    by_contra hne
    exact hF ⟨F, hne, rfl⟩
  have h7 : k₁ * W = 0 := funext fun t' => by
    show (if t' = t then k else 0) ᵥ* W = 0
    split_ifs
    · exact hk
    · exact zero_vecMul _
  have h8 : (Y + s • k₁) * X = g ((Y + s • k₁) * W) := h6 _ (interior_subset hY4) hY2
  have h9 := h6 _ (interior_subset hY3) hY1
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul s k₁ W, h7, smul_zero, add_zero, ← h9,
    add_eq_left, Matrix.smul_mul] at h8
  have h10 : (if t = t then k else 0) ᵥ* X = 0 :=
    congrFun ((smul_eq_zero.1 h8).resolve_left hs0) t
  rwa [ite_eq_left rfl] at h10

omit [Fintype T] in
/-- **The matrix `Z'` of Lemma 7:** if `k W = 0` implies `k X = 0`, then `X = W Z'`. -/
private theorem exists_eq_mul (h : ∀ k : J → ℝ, k ᵥ* W = 0 → k ᵥ* X = 0) :
    ∃ Z' : Matrix d d ℝ, X = W * Z' := by
  classical
  -- the linear map `k W ↦ k X` on the range of `W`
  let f : (J → ℝ) →ₗ[ℝ] (d → ℝ) := W.vecMulLinear
  let f' : (J → ℝ) →ₗ[ℝ] (d → ℝ) := X.vecMulLinear
  have h1 : LinearMap.ker f ≤ LinearMap.ker f' := fun k hk => h k hk
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    (((LinearMap.ker f).liftQ f' h1) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  have h2 : ∀ k, L (k ᵥ* W) = k ᵥ* X := by
    intro k
    have h3 := DFunLike.congr_fun hL ⟨f k, LinearMap.mem_range_self f k⟩
    have h4 : f.quotKerEquivRange.symm ⟨f k, LinearMap.mem_range_self f k⟩
        = (LinearMap.ker f).mkQ k := f.quotKerEquivRange_symm_apply_image k _
    refine h3.trans ?_
    show (LinearMap.ker f).liftQ f' h1 (f.quotKerEquivRange.symm _) = _
    rw [h4]
    exact (LinearMap.ker f).liftQ_apply f' k
  refine ⟨LinearMap.toMatrix' L |>.transpose, funext fun j => ?_⟩
  have h3 := h2 (Pi.single j 1)
  rw [single_one_vecMul, single_one_vecMul] at h3
  refine h3.symm.trans ?_
  show L (W j) = W j ᵥ* (LinearMap.toMatrix' L).transpose
  rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]

/-- The inverse of `a.quad`. -/
private noncomputable def den₁ : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, z => z

/-- `den₁` is the inverse of `a.quad` at arguments that are not zero. -/
private theorem quad_mul_den₁ (a : Act) {z : ℝ} (hz : z ≠ 0) : a.quad z * den₁ a z = 1 := by
  cases a
  · exact one_mul _
  · exact inv_mul_cancel₀ hz

/-- `den₁` does not vanish at arguments that are not zero. -/
private theorem den₁_ne_zero (a : Act) {z : ℝ} (hz : z ≠ 0) : den₁ a z ≠ 0 := by
  cases a
  · exact one_ne_zero
  · exact hz

/-- `den₁` is analytic. -/
private theorem analyticAt_den₁ (a : Act) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} {x₀ : P} (hf : AnalyticAt ℝ f x₀) : AnalyticAt ℝ (fun x => den₁ a (f x)) x₀ := by
  cases a
  · exact analyticAt_const
  · exact hf

omit [Fintype T] in
/-- A row of the motion of the input depends only on the same row of the input. -/
private theorem tangent_congr₁ {χ : Normalization} {Z : Matrix d d ℝ} {v v' : Matrix T d ℝ} {t : T}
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

omit [Fintype J] in
/-- At generic inputs the argument of a gate does not vanish. -/
private theorem generically_arg {c : Matrix d J ℝ} {j : J} {y : d → ℝ} (hy : (y ᵥ* c) j ≠ 0)
    (t : T) : Generically fun v : Matrix T d ℝ => (v * c) t j ≠ 0 :=
  ⟨fun v => (v * c) t j, fun _ _ => analyticAt_mul_apply
    (fun l => analyticAt_entry analyticAt_id t l) fun _ => analyticAt_const,
      ⟨Matrix.of fun _ => y, hy⟩, fun _ hv => hv⟩

/-- **Two inputs with the same row at a token** at which a number `p_tj` differs, and the argument
of a gate does not vanish. -/
private theorem exists_differ₁ (hK : K.Analytic) {c : Matrix d J ℝ} {j : J} {y : d → ℝ}
    (hy : (y ᵥ* c) j ≠ 0) {t : T} {v₁ v₂ : Matrix T d ℝ} (h : v₁ t = v₂ t)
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
    (generically_arg hy t).comp_linearMap
      (ContinuousLinearMap.fst ℝ (Matrix T d ℝ) (Matrix T d ℝ)) fun v => ⟨(v, 0), rfl⟩
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists_mem
  exact ⟨x.1, u x, (ite_eq_left rfl).symm, sub_ne_zero.1 hx1, hx2⟩

/-- **The gates stand still** (Lemma 7, "The output gates" and "The change of basis"): if the
motions `ż` of the arguments of the gates satisfy `ż_tj a.quad(z_tj) / p_tj = ψ_tj` with constants
`ψ` for almost all inputs, then `Z ∈ 𝔤` and the columns of the gates move by `-Z c`. -/
private theorem gates_still₁ [Nonempty J] {χ : Normalization} (hK : K.Analytic) {y : d → ℝ}
    (hy : ∀ j, (y ᵥ* G.col φ) j ≠ 0)
    (hvar : ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j)
    {Z : Matrix d d ℝ} {φ' : G.Wt d} {ψ : T → J → ℝ}
    (h : ∀ᵐ v ∂(Measure.addHaar : Measure (Matrix T d ℝ)),
      ((∀ t j, (v * G.col φ) t j ≠ 0) ∧ ∀ t j, K.val θ v t j ≠ 0) ∧
        ∀ t j, (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
          * a.quad ((v * G.col φ) t j) / K.val θ v t j = ψ t j) :
    Z ∈ χ.lie d ∧ G.dotCol φ φ' = -(Z * G.col φ) := by
  have hKv := hK.val_right θ
  -- `ż = ψ p z` (or `ψ p`), first for almost all inputs, then for all
  have h1 : ∀ t j (v : Matrix T d ℝ), (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
      = ψ t j * (K.val θ v t j * den₁ a ((v * G.col φ) t j)) := by
    intro t j
    have e1 : ∀ (c : Matrix d J ℝ) v, AnalyticAt ℝ (fun v : Matrix T d ℝ => (v * c) t j) v :=
      fun c v => analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t l)
        fun _ => analyticAt_const
    have e2 : ∀ v, AnalyticAt ℝ (fun v : Matrix T d ℝ => (tangent χ Z v * G.col φ) t j) v :=
      fun v => analyticAt_mul_apply (fun l => analyticAt_entry
        (analyticAt_tangent χ Z analyticAt_id) t l) fun _ => analyticAt_const
    refine eq_of_ae (continuous_iff_continuousAt.2 fun v =>
        ((e2 v).fun_add (e1 (G.dotCol φ φ') v)).continuousAt)
      (continuous_iff_continuousAt.2 fun v => (analyticAt_const.fun_mul
        ((analyticAt_entry (hKv v (Set.mem_univ _)) t j).fun_mul
          (analyticAt_den₁ a (e1 (G.col φ) v)))).continuousAt) ?_
    filter_upwards [h] with v hv
    have e3 := hv.2 t j
    have e4 := hv.1.2 t j
    have e5 := quad_mul_den₁ a (hv.1.1 t j)
    rw [← e3]
    field_simp
    linear_combination (-(tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j) * e5
  refine mem_lie_of_tangent (T := T) hy fun j => ?_
  -- the numbers `p` differ at two inputs with the same row, so `ψ = 0`
  obtain ⟨t, v₁, v₂, hv, hne'⟩ := hvar j
  obtain ⟨v, v', hvv, hpp, hzv⟩ := exists_differ₁ hK (hy j) hv hne'
  have h2 : ψ t j = 0 := by
    have e1 := h1 t j v
    have e2 := h1 t j v'
    have e3 : ∀ c : Matrix d J ℝ, (v * c) t j = (v' * c) t j := fun c => by
      show v t ⬝ᵥ _ = v' t ⬝ᵥ _
      rw [hvv]
    have e4 : (tangent χ Z v * G.col φ) t j = (tangent χ Z v' * G.col φ) t j := by
      show tangent χ Z v t ⬝ᵥ _ = tangent χ Z v' t ⬝ᵥ _
      rw [tangent_congr₁ hvv]
    rw [Matrix.add_apply, ← e3, ← e3, ← e4] at e2
    rw [Matrix.add_apply] at e1
    have e5 : ψ t j * ((K.val θ v t j - K.val θ v' t j) * den₁ a ((v * G.col φ) t j)) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 e5).resolve_right (mul_ne_zero (sub_ne_zero.2 hpp) (den₁_ne_zero a hzv))
  exact ⟨t, fun v => by simpa only [h2, zero_mul] using h1 t j v⟩

/-- **The motion along a pair of equation (8),** when no argument of a gate moves: `M(F)` moves by
the numbers `Ξ` times itself. -/
private theorem rowsMove_of_pair {Ξ : K.pairs θ → J → ℝ}
    (hΞ : ∀ (x : K.pairs θ) (t : T) (f : J → ℝ),
      fderiv ℝ (m 1) f (fun j => (x : K.Wt d × (T → J → ℝ)).2 t j * f j) = fun j => Ξ x j * m 1 f j)
    (x : K.pairs θ) {v w : Matrix T d ℝ} (ς : T × J → ℝ) {η : K.Wt d × G.Wt d}
    (hz : w * G.col φ + v * G.dotCol φ η.2 = 0)
    (hp : ∀ t j, (fderiv ℝ (K.val θ) v w + K.dot θ v η.1) t j
      = (x : K.Wt d × (T → J → ℝ)).2 t j * K.val θ v t j) (W : Matrix J d ℝ) :
    rowsMove (m 1) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς (w, η)) * W
      = onRows (m 1) (gatedVal K G a θ φ v ς) * Matrix.of fun j i => Ξ x j * W j i := by
  have h1 : rowsMove (m 1) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς (w, η))
      = Matrix.of fun t j => Ξ x j * onRows (m 1) (gatedVal K G a θ φ v ς) t j := by
    refine funext fun t => ?_
    have e1 : gatedMove K G a θ φ 1 v ς (w, η) t
        = fun j => (x : K.Wt d × (T → J → ℝ)).2 t j * gatedVal K G a θ φ v ς t j := by
      funext j
      have e2 : (w * G.col φ + v * G.dotCol φ η.2) t j = 0 := congrFun (congrFun hz t) j
      show a.slope 1 ((v * G.col φ) t j) (ς (t, j))
            * ((w * G.col φ + v * G.dotCol φ η.2) t j * K.val θ v t j)
          + 1 * (a.level ((v * G.col φ) t j) (ς (t, j))
            * (fderiv ℝ (K.val θ) v w + K.dot θ v η.1) t j)
        = (x : K.Wt d × (T → J → ℝ)).2 t j
          * (a.level ((v * G.col φ) t j) (ς (t, j)) * K.val θ v t j)
      rw [e2, hp t j]
      ring
    rw [rowsMove_apply, e1]
    exact hΞ x t _
  rw [h1]
  refine Matrix.ext fun t i => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Lemma 7 for a layer `M(F) W`** with the gated numbers `F` and a map `M` of the rows, at good
weights of the core and of the gates. The matrix `X` is the motion of `W`. If for almost all inputs
and numbers of the gates the motion of the output is a function `g` of the output, then `Z ∈ 𝔤`,
the output moves by `y Z'` at all inputs and numbers, and it does not move along what is left of the
direction after the change of basis. -/
private theorem oneLayer_core [Nonempty T] [Nonempty J] (hm : RowMap m) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₁ : ℕ} (hg : GoodCore K m θ s₁) {y : d → ℝ}
    (hy : ∀ j, (y ᵥ* G.col φ) j ≠ 0) (hW : ∀ j, W j ≠ 0) {χ : Normalization}
    {ν : Measure (Matrix T d ℝ × (T × J → ℝ))} (hν : ν.IsAddHaarMeasure) {Z : Matrix d d ℝ}
    {η : K.Wt d × G.Wt d} {g : Matrix T d ℝ → Matrix T d ℝ}
    (h : ∀ᵐ x ∂ν, rowsMove (m 1) (gatedVal K G a θ φ x.1 x.2)
          (gatedMove K G a θ φ 1 x.1 x.2 (tangent χ Z x.1, η)) * W
        + onRows (m 1) (gatedVal K G a θ φ x.1 x.2) * X
      = g (onRows (m 1) (gatedVal K G a θ φ x.1 x.2) * W)) :
    Z ∈ χ.lie d ∧ ∃ Z' : Matrix d d ℝ,
      (∀ v ς, rowsMove (m 1) (gatedVal K G a θ φ v ς)
            (gatedMove K G a θ φ 1 v ς (tangent χ Z v, η)) * W
          + onRows (m 1) (gatedVal K G a θ φ v ς) * X
        = onRows (m 1) (gatedVal K G a θ φ v ς) * W * Z') ∧
      ∀ v ς, rowsMove (m 1) (gatedVal K G a θ φ v ς) (gatedMove K G a θ φ 1 v ς
            (0, (η.1 + ((Z * θ.1, 0) : K.Wt d), η.2 + ((Z * φ.1, 0) : G.Wt d)))) * W
          + onRows (m 1) (gatedVal K G a θ φ v ς) * (X - W * Z') = 0 := by
  classical
  obtain ⟨Ξ, hΞ⟩ := hg.passes
  have hKv := hK.val_right θ
  -- the motions of the arguments of the gates and of the numbers `p`, and `ξ` and `ψ` of equation
  -- (7)
  let zd : Matrix T d ℝ → Matrix T J ℝ := fun v => tangent χ Z v * G.col φ + v * G.dotCol φ η.2
  let pd : Matrix T d ℝ → Matrix T J ℝ := fun v =>
    fderiv ℝ (K.val θ) v (tangent χ Z v) + K.dot θ v η.1
  let ξ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    pd v t j / K.val θ v t j + zd v t j * a.lin ((v * G.col φ) t j)
  let ψ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    zd v t j * a.quad ((v * G.col φ) t j) / K.val θ v t j
  -- the arguments of the gates and the numbers `p` do not vanish at almost all inputs
  have h0 : ∀ᵐ v ∂(Measure.addHaar : Measure (Matrix T d ℝ)),
      (∀ t j, (v * G.col φ) t j ≠ 0) ∧ ∀ t j, K.val θ v t j ≠ 0 := by
    refine Generically.ae (Generically.and (Generically.all fun t => Generically.all fun j =>
      generically_arg (hy j) t) (Generically.all fun t => Generically.all fun j => ?_)) _
    obtain ⟨v, hv⟩ := hg.value (t, j)
    exact ⟨fun v => K.val θ v t j, fun v hv => analyticAt_entry (hKv v hv) t j, ⟨v, hv⟩,
      fun _ hv => hv⟩
  -- the equation for almost all inputs and almost all gated numbers `F`
  have h1 : ∀ᵐ v ∂(Measure.addHaar : Measure (Matrix T d ℝ)),
      ((∀ t j, (v * G.col φ) t j ≠ 0) ∧ ∀ t j, K.val θ v t j ≠ 0) ∧
        ∀ᵐ F ∂(Measure.addHaar : Measure (Matrix T J ℝ)), rowsMove (m 1) F
            (Matrix.of fun t j => ξ v t j * F t j - ψ v t j * F t j ^ 2) * W + onRows (m 1) F * X
          = g (onRows (m 1) F * W) := by
    filter_upwards [h0, ae_ae_of_ae h] with v hv hv'
    exact ⟨hv, ae_gated (Q := fun F F' => rowsMove (m 1) F F' * W + onRows (m 1) F * X
      = g (onRows (m 1) F * W)) hv.1 hv.2 (tangent χ Z v, η) hv'⟩
  obtain ⟨v₀, hv₀, hF₀⟩ := h1.exists
  -- `ξ` and `ψ` are constants
  have h2 : ∀ᵐ v ∂(Measure.addHaar : Measure (Matrix T d ℝ)),
      ((∀ t j, (v * G.col φ) t j ≠ 0) ∧ ∀ t j, K.val θ v t j ≠ 0) ∧ ξ v = ξ v₀ ∧ ψ v = ψ v₀ := by
    filter_upwards [h1] with v hv
    have e0 := eq_zero_of_rowsMove (T := T) (ξ := ξ v - ξ v₀) (ψ := ψ v - ψ v₀) hm hW fun F => by
      refine eq_of_ae (f := fun F : Matrix T J ℝ => rowsMove (m 1) F (Matrix.of fun t j =>
          (ξ v - ξ v₀) t j * F t j - (ψ v - ψ v₀) t j * F t j ^ 2) * W) (g := fun _ => 0)
        (continuous_iff_continuousAt.2 fun F => ?_) continuous_const ?_ F
      · have e1 : AnalyticAt ℝ (fun F : Matrix T J ℝ => (Matrix.of fun t j =>
            (ξ v - ξ v₀) t j * F t j - (ψ v - ψ v₀) t j * F t j ^ 2 : Matrix T J ℝ)) F :=
          analyticAt_matrix fun t j =>
            (analyticAt_const.fun_mul (analyticAt_entry analyticAt_id t j)).fun_sub
              (analyticAt_const.fun_mul ((analyticAt_entry analyticAt_id t j).fun_pow 2))
        exact (analyticAt_matrix_mul (analyticAt_rowsMove (μ := fun _ : Matrix T J ℝ => (1 : ℝ))
          (fun t => hm.analyticAt 1 _ (Or.inl one_ne_zero)) analyticAt_const analyticAt_id e1)
            analyticAt_const).continuousAt
      · filter_upwards [hv.2, hF₀] with F e1 e2
        have e3 : (Matrix.of fun t j => (ξ v - ξ v₀) t j * F t j
            - (ψ v - ψ v₀) t j * F t j ^ 2 : Matrix T J ℝ)
              = (Matrix.of fun t j => ξ v t j * F t j - ψ v t j * F t j ^ 2)
                - Matrix.of fun t j => ξ v₀ t j * F t j - ψ v₀ t j * F t j ^ 2 :=
          funext fun t => funext fun j => by
            simp only [Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]
            ring
        rw [e3, map_sub, Matrix.sub_mul, eq_sub_of_add_eq e1, eq_sub_of_add_eq e2, sub_self]
    exact ⟨hv.1, sub_eq_zero.1 e0.1, sub_eq_zero.1 e0.2⟩
  -- the gates stand still
  obtain ⟨hZ, hφ'⟩ := gates_still₁ (a := a) (χ := χ) (Z := Z) (φ' := η.2) (ψ := ψ v₀) hK hy
    hg.varies (h2.mono fun v hv => ⟨hv.1, fun t j => congrFun (congrFun hv.2.2 t) j⟩)
  have h3 : ∀ v, zd v = 0 := by
    intro v
    show tangent χ Z v * G.col φ + v * G.dotCol φ η.2 = 0
    rw [tangent_of_mem_lie hZ, hφ', Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  -- the numbers `p` move by multiples of themselves
  have h4 : ∀ v t j, (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v η.1) t j
      = ξ v₀ t j * K.val θ v t j := by
    intro v t j
    refine eq_of_ae (f := fun v : Matrix T d ℝ => (fderiv ℝ (K.val θ) v (v * Z)
      + K.dot θ v η.1) t j) (g := fun v => ξ v₀ t j * K.val θ v t j)
        (continuous_iff_continuousAt.2 fun v => ?_) (continuous_iff_continuousAt.2 fun v =>
          (analyticAt_const.fun_mul (analyticAt_entry (hKv v (Set.mem_univ _)) t j)).continuousAt)
            ?_ v
    · have e2 : AnalyticAt ℝ (fun v : Matrix T d ℝ => fderiv ℝ (K.val θ) v (v * Z)) v :=
        analyticAt_fderiv_apply (hKv v (Set.mem_univ _)) analyticAt_id
          (analyticAt_matrix_mul analyticAt_id analyticAt_const)
      exact (analyticAt_entry (e2.fun_add (hK.dot θ η.1 v (Set.mem_univ _))) t j).continuousAt
    · filter_upwards [h2] with v hv
      have e2 : ξ v t j = ξ v₀ t j := congrFun (congrFun hv.2.1 t) j
      have e4 : ξ v t j = pd v t j / K.val θ v t j := by
        show _ + zd v t j * _ = _
        rw [h3, Matrix.zero_apply, zero_mul, add_zero]
      have e5 : pd v t j = (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v η.1) t j := by
        show (fderiv ℝ (K.val θ) v (tangent χ Z v) + K.dot θ v η.1) t j = _
        rw [tangent_of_mem_lie hZ]
      rw [← e5, ← e2, e4, div_mul_cancel₀ _ (hv.1.2 t j)]
  let x : K.pairs θ := ⟨_, Core.mem_pairs_add hK h4⟩
  -- the motion of the output at all inputs and numbers
  have h5 : ∀ v ς, rowsMove (m 1) (gatedVal K G a θ φ v ς)
        (gatedMove K G a θ φ 1 v ς (tangent χ Z v, η)) * W
      = onRows (m 1) (gatedVal K G a θ φ v ς) * Matrix.of fun j i => Ξ x j * W j i := by
    intro v ς
    refine rowsMove_of_pair (Ξ := fun x => Ξ x) hΞ x ς (h3 v) (fun t j => ?_) W
    rw [tangent_of_mem_lie hZ]
    exact h4 v t j
  -- the write
  have h6 : ∀ᵐ F ∂(Measure.addHaar : Measure (Matrix T J ℝ)),
      onRows (m 1) F * ((Matrix.of fun j i => Ξ x j * W j i) + X)
        = g (onRows (m 1) F * W) := by
    obtain ⟨v, hv, hv'⟩ := (h0.and (ae_ae_of_ae h)).exists
    refine (ae_gated (a := a) (Q := fun F _ =>
      onRows (m 1) F * ((Matrix.of fun j i => Ξ x j * W j i) + X) = g (onRows (m 1) F * W))
        hv.1 hv.2 (tangent χ Z v, η) ?_)
    filter_upwards [hv'] with ς hς
    rw [Matrix.mul_add, ← h5]
    exact hς
  obtain ⟨Z', hZ'⟩ := exists_eq_mul fun k hk => vecMul_eq_zero_of_ae hm h6 hk
  refine ⟨hZ, Z', fun v ς => ?_, fun v ς => ?_⟩
  · rw [h5, ← Matrix.mul_add, hZ', Matrix.mul_assoc]
  · have e1 := rowsMove_of_pair (a := a) (Ξ := fun x => Ξ x) hΞ x (v := v) (w := 0) ς
      (η := (η.1 + ((Z * θ.1, 0) : K.Wt d), η.2 + ((Z * φ.1, 0) : G.Wt d))) (φ := φ)
      (by rw [G.mem_still.1 (Gate.mem_still_add hG hφ'), Matrix.zero_mul, Matrix.mul_zero,
        add_zero]) (fun t j => by
          rw [map_zero, zero_add]
          exact x.2 v t j) W
    rw [e1, ← Matrix.mul_add, ← hZ', sub_add_cancel_right, add_neg_cancel, Matrix.mul_zero]

end Measure

/-! ### Generic weights -/

section Weights

omit [Fintype T] in
/-- At generic weights of the gates all their arguments differ from zero at some input. -/
private theorem generically_exists_args {s₂ : ℕ} (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hGr : G.Rigid d s₂) :
    Generically fun φ : G.Wt d => ∃ y : d → ℝ, ∀ j, (y ᵥ* G.col φ) j ≠ 0 := by
  obtain ⟨φ₀, -, y, hy, -⟩ := hGr
  refine Generically.mono (Generically.all fun j => ?_) fun φ h => ⟨y, h⟩
  exact ⟨fun φ => (y ᵥ* G.col φ) j, fun φ hφ => Finset.analyticAt_fun_sum _ fun l _ =>
    analyticAt_const.fun_mul (analyticAt_entry (Gate.analyticOnNhd_col hG φ hφ) l j),
      ⟨φ₀, (hy j).ne'⟩, fun _ h => h⟩

omit [Fintype T] [Fintype J] in
/-- The identity on every row does not change the motions. -/
private theorem rowsMove_id (F F' : Matrix T J ℝ) :
    rowsMove (fun x : J → ℝ => x) F F' = F' := funext fun t => by
  rw [rowsMove_apply, fderiv_fun_id]
  rfl

omit [Fintype J] in
/-- The motion of the matrix `γ ⊙ Ω` without a change of basis `Z'`. -/
private theorem scaleRows_sub (γ γ' : J → ℝ) (Ω Ω' : Matrix J d ℝ) (Z' : Matrix d d ℝ) :
    scaleRows γ' Ω + scaleRows γ (Ω' - Ω * Z')
      = scaleRows γ' Ω + scaleRows γ Ω' - scaleRows γ Ω * Z' := Matrix.ext fun j i => by
  have h1 : (scaleRows γ Ω * Z') j i = γ j * (Ω * Z') j i := by
    show ∑ l, γ j * Ω j l * Z' l i = γ j * ∑ l, Ω j l * Z' l i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  rw [Matrix.sub_apply, h1]
  show γ' j * Ω j i + γ j * (Ω' j i - (Ω * Z') j i)
    = γ' j * Ω j i + γ j * Ω' j i - γ j * (Ω * Z') j i
  ring

end Weights

/-- At the true numbers the output with free numbers is that of the layer, for the first kind. -/
theorem gatedFree_extends (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) :
    (gatedFree (d := d) K G a).Extends := by
  refine ⟨fun q v => ?_, fun q v w η => ?_⟩
  · refine Matrix.ext fun t i => Finset.sum_congr rfl fun j _ => ?_
    show a.level _ (Real.sigmoid _) * K.val q.1.1 v t j * q.2 j i
      = a.fn _ * K.val q.1.1 v t j * q.2 j i
    rw [level_sigmoid]
  · refine Matrix.ext fun t i => ?_
    have h1 := hasDerivAt_out_both (gated_analytic (a := a) hK hG) q η v w t i
    have h2 := hasDerivAt_lineSum_one (a := a) hK hG rowMap_id q.1.1 η.1.1 q.1.2 η.1.2 v w t
      (c := fun ρ j => q.2 j i + ρ * η.2 j i) (c' := fun j => η.2 j i) fun j => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.2 j i)).const_add (q.2 j i)
    refine Eq.trans ?_ ((h1.unique h2).symm.trans (by rw [add_comm]))
    simp only [zero_mul, add_zero]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (fun x y : ℝ => x + y) (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [rowsMove_apply, fderiv_fun_id]
    rfl

/-- At the true numbers the output with free numbers is that of the layer, for the second kind. -/
theorem gatedNormFree_extends {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) (hε : ∀ b, 0 < ε b) :
    (gatedNormFree (d := d) K G a grp ε).Extends := by
  refine ⟨fun q v => ?_, fun q v w η => ?_⟩
  · refine Matrix.ext fun t i => Finset.sum_congr rfl fun j _ => ?_
    have e1 : gatedVal K G a q.1.1.1 q.1.1.2 v (trueNum G q.1.1.2 v) t
        = fun l => a.fn ((v * G.col q.1.1.2) t l) * K.val q.1.1.1 v t l :=
      funext fun l => congrArg (· * K.val q.1.1.1 v t l) (level_sigmoid a _)
    show rmsGroups grp ε (gatedVal K G a q.1.1.1 q.1.1.2 v (trueNum G q.1.1.2 v) t) j
        * (q.1.2 j * q.2 j i)
      = q.1.2 j * rmsGroups grp ε (fun l => a.fn ((v * G.col q.1.1.2) t l) * K.val q.1.1.1 v t l) j
        * q.2 j i
    rw [e1]
    ring
  · refine Matrix.ext fun t i => ?_
    have h1 := hasDerivAt_out_both (gatedNorm_analytic₁ (a := a) (grp := grp) hK hG hε) q η v w t i
    have h2 := hasDerivAt_lineSum_one (a := a) hK hG (rowMap_rmsGroups (grp := grp) hε a) q.1.1.1
      η.1.1.1 q.1.1.2 η.1.1.2 v w t
      (c := fun ρ j => (q.1.2 j + ρ * η.1.2 j) * (q.2 j i + ρ * η.2 j i))
      (c' := fun j => η.1.2 j * q.2 j i + q.1.2 j * η.2 j i) fun j => by
        have e1 : HasDerivAt (fun ρ : ℝ => q.1.2 j + ρ * η.1.2 j) (η.1.2 j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.1.2 j)).const_add (q.1.2 j)
        have e2 : HasDerivAt (fun ρ : ℝ => q.2 j i + ρ * η.2 j i) (η.2 j i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.2 j i)).const_add (q.2 j i)
        refine (e1.fun_mul e2).congr_deriv ?_
        ring
    simp only [unit_one_sq] at h2
    refine Eq.trans ?_ ((h1.unique (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun ρ => ?_))).symm.trans (by rw [add_comm]))
    · simp only [zero_mul, add_zero]
      rw [Finset.sum_add_distrib]
      rfl
    · have e1 : ∀ x y z : ℝ, x * y * z = y * (x * z) := fun x y z => by ring
      exact Finset.sum_congr rfl fun j _ => e1 _ _ _

/-- **Lemma 7 for the layers with `f_t = g_t ⊙ p_t`.** The core has `s₁` symmetries and no others,
and every channel depends on another token; at some weights and some input all arguments of the
gates are positive. -/
theorem gated_oneLayer [Nonempty T] [Nonempty J] [Nonempty d] {s₁ s₂ : ℕ} (hK : K.Symmetric d s₁)
    (hKr : K.Rigid d s₁) (hvar : K.Varies d) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hGr : G.Rigid d s₂) (χ : Normalization)
    (ν : Measure (Matrix T d ℝ × (T × (gatedFree (d := d) K G a).J → ℝ))) [ν.IsAddHaarMeasure] :
    Generically fun q => (gatedFree (d := d) K G a).OneLayer χ ν q := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hKa := hK.analytic
  have hs := gatedFree_extends (d := d) (a := a) hKa hG
  -- good weights
  have h1 : Generically fun q : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      (GoodCore K (fun _ x => x) q.1.1 s₁ ∧ ∃ y : d → ℝ, ∀ j, (y ᵥ* G.col q.1.2) j ≠ 0)
        ∧ ∀ j, q.2 j i₀ ≠ 0 :=
    (((generically_goodCore hK hKr hvar).comp_linearMap
      ((ContinuousLinearMap.fst ℝ (K.Wt d) (G.Wt d)).comp
        (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)))
          fun x => ⟨((x, 0), 0), rfl⟩).and
      ((generically_exists_args hG hGr).comp_linearMap
        ((ContinuousLinearMap.snd ℝ (K.Wt d) (G.Wt d)).comp
          (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)))
            fun x => ⟨((0, x), 0), rfl⟩)).and
      ((generically_ne_zero i₀).comp_linearMap
        (ContinuousLinearMap.snd ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)) fun x => ⟨(0, x), rfl⟩)
  refine Generically.mono (E := (gated (d := d) K G a).Wt) h1 fun q hq Z η g h => ?_
  obtain ⟨⟨hg, y, hy⟩, hω⟩ := hq
  have hW : ∀ j, q.2 j ≠ 0 := fun j h0 => hω j (congrFun h0 i₀)
  obtain ⟨hZ, Z', h2, h3⟩ := oneLayer_core (J := J) (a := a) (ν := ν) (W := q.2) (X := η.2)
    (η := η.1) (χ := χ) (Z := Z) (g := g) rowMap_id hKa hG hg hy hW (by assumption)
      (h.mono fun x hx => by
        rw [rowsMove_id]
        exact hx)
  simp only [rowsMove_id] at h2 h3
  -- the direction without the change of basis
  refine ⟨hZ, Z', ((η.1.1 + ((Z * q.1.1.1, 0) : K.Wt d), η.1.2 + ((Z * q.1.2.1, 0) : G.Wt d)),
    η.2 - q.2 * Z'), fun v => ?_, ?_, fun v ς => h2 v ς⟩
  · have h4 := hs.move_num q v 0 ((η.1.1 + ((Z * q.1.1.1, 0) : K.Wt d),
      η.1.2 + ((Z * q.1.2.1, 0) : G.Wt d)), η.2 - q.2 * Z')
    rw [map_zero, zero_add] at h4
    exact h4.symm.trans (h3 v _)
  · refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_
    · exact (neg_add_cancel_comm_assoc (Z * q.1.1.1) η.1.1.1).symm
    · show η.1.1.2 = 0 + (η.1.1.2 + 0)
      rw [zero_add, add_zero]
    · exact (neg_add_cancel_comm_assoc (Z * q.1.2.1) η.1.2.1).symm
    · show η.1.2.2 = 0 + (η.1.2.2 + 0)
      rw [zero_add, add_zero]
    · exact (add_sub_cancel (q.2 * Z') η.2).symm

/-- **Lemma 7 for the layers with `f_t = γ ⊙ N(g_t ⊙ o_t)`.** -/
theorem gatedNorm_oneLayer [Nonempty T] [Nonempty J] [Nonempty d] {B : Type} [DecidableEq B]
    {grp : J → B} {ε : B → ℝ} {s₁ s₂ : ℕ} (hK : K.Fixed d s₁) (hKr : K.Rigid d s₁)
    (hvar : K.Varies d) (hG : AnalyticOnNhd ℝ G.up Set.univ) (hGr : G.Rigid d s₂)
    (hε : ∀ b, 0 < ε b) (χ : Normalization)
    (ν : Measure (Matrix T d ℝ × (T × (gatedNormFree (d := d) K G a grp ε).J → ℝ)))
    [ν.IsAddHaarMeasure] :
    Generically fun q => (gatedNormFree (d := d) K G a grp ε).OneLayer χ ν q := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hKa := hK.analytic
  have hs := gatedNormFree_extends (d := d) (a := a) (grp := grp) hKa hG hε
  have hm := rowMap_rmsGroups (grp := grp) hε a
  -- good weights
  have h1 : Generically fun q : ((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ =>
      ((GoodCore K (fun μ => rmsGroups grp fun b => ε b * a.unit μ ^ 2) q.1.1.1 s₁
        ∧ ∃ y : d → ℝ, ∀ j, (y ᵥ* G.col q.1.1.2) j ≠ 0) ∧ ∀ j, q.1.2 j ≠ 0)
          ∧ ∀ j, q.2 j i₀ ≠ 0 := by
    have e1 : Generically fun γ : J → ℝ => ∀ j, γ j ≠ 0 := Generically.all fun j =>
      ⟨fun γ => γ j, fun _ _ => analyticAt_pi_iff.1 analyticAt_id j, ⟨fun _ => 1, one_ne_zero⟩,
        fun _ h => h⟩
    let l₁ := ContinuousLinearMap.fst ℝ ((K.Wt d × G.Wt d) × (J → ℝ)) (Matrix J d ℝ)
    let l₂ := (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (J → ℝ)).comp l₁
    exact ((((generically_goodCore_fixed hK hKr hvar).comp_linearMap
      ((ContinuousLinearMap.fst ℝ (K.Wt d) (G.Wt d)).comp l₂)
          fun x => ⟨(((x, 0), 0), 0), rfl⟩).and
      ((generically_exists_args hG hGr).comp_linearMap
        ((ContinuousLinearMap.snd ℝ (K.Wt d) (G.Wt d)).comp l₂)
            fun x => ⟨(((0, x), 0), 0), rfl⟩)).and
      (e1.comp_linearMap ((ContinuousLinearMap.snd ℝ (K.Wt d × G.Wt d) (J → ℝ)).comp l₁)
        fun x => ⟨((0, x), 0), rfl⟩)).and
      ((generically_ne_zero i₀).comp_linearMap
        (ContinuousLinearMap.snd ℝ ((K.Wt d × G.Wt d) × (J → ℝ)) (Matrix J d ℝ))
          fun x => ⟨(0, x), rfl⟩)
  refine Generically.mono (E := (gatedNorm (d := d) K G a grp ε).Wt) h1 fun q hq Z η g h => ?_
  obtain ⟨⟨⟨hg, y, hy⟩, hγ⟩, hω⟩ := hq
  have hW : ∀ j, scaleRows q.1.2 q.2 j ≠ 0 := fun j h0 =>
    mul_ne_zero (hγ j) (hω j) (congrFun h0 i₀)
  obtain ⟨hZ, Z', h2, h3⟩ := oneLayer_core (a := a) (ν := ν) (W := scaleRows q.1.2 q.2)
    (X := scaleRows η.1.2 q.2 + scaleRows q.1.2 η.2) (η := η.1.1) (χ := χ) (Z := Z) (g := g) hm hKa
      hG hg hy hW (by assumption) (by
        simp only [unit_one_sq]
        exact h)
  simp only [unit_one_sq] at h2 h3
  -- the direction without the change of basis
  refine ⟨hZ, Z', (((η.1.1.1 + ((Z * q.1.1.1.1, 0) : K.Wt d),
    η.1.1.2 + ((Z * q.1.1.2.1, 0) : G.Wt d)), η.1.2), η.2 - q.2 * Z'), fun v => ?_, ?_,
      fun v ς => h2 v ς⟩
  · have h4 := hs.move_num q v 0 (((η.1.1.1 + ((Z * q.1.1.1.1, 0) : K.Wt d),
      η.1.1.2 + ((Z * q.1.1.2.1, 0) : G.Wt d)), η.1.2), η.2 - q.2 * Z')
    rw [map_zero, zero_add] at h4
    exact h4.symm.trans ((congrArg (fun X : Matrix J d ℝ => (_ : Matrix T d ℝ)
      + (_ : Matrix T J ℝ) * X) (scaleRows_sub (J := J) q.1.2 η.1.2 q.2 η.2 Z')).trans (h3 v _))
  · refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_) ?_
    · exact (neg_add_cancel_comm_assoc (Z * q.1.1.1.1) η.1.1.1.1).symm
    · show η.1.1.1.2 = 0 + (η.1.1.1.2 + 0)
      rw [zero_add, add_zero]
    · exact (neg_add_cancel_comm_assoc (Z * q.1.1.2.1) η.1.1.2.1).symm
    · show η.1.1.2.2 = 0 + (η.1.1.2.2 + 0)
      rw [zero_add, add_zero]
    · exact (zero_add η.1.2).symm
    · exact (add_sub_cancel (q.2 * Z') η.2).symm

end LinearHybrid
