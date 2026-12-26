import LinearHybrid.Words.Affine
import LinearHybrid.Words.SkipMap

/-!
# The word vectors move by a change of basis

Paper, proof of Theorem 10, from "Closed gates" to "The count". A direction `η` of the weights after
the table and motions `δ(e, ς)` of all words, with a word vector `e` near a row `y` and small
numbers `ς` of the gates, are flat on all sequences of words. Then the word vectors move by
`e ↦ e Z` with a matrix `Z`, and `(Z, η)` satisfies equation (13) for real inputs.

* `coreMove`, `argMove`: the motions of the numbers of the core and of the arguments of the gates.
* `SingleRow`: what the proof uses of the map of the rows, the identity or a normalization.
* `WordWeights`: what it uses of the weights of the layer.
* `WordWeights.exists_basisChange`: the statement.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- The matrix with the row `x` at the token `s` and zeros elsewhere. -/
def rowAt [DecidableEq T] (s : T) (x : d → ℝ) : Matrix T d ℝ :=
  Matrix.of fun s' => if s' = s then x else 0

/-- **The motion of the numbers of the core** when the hidden state `h` moves by `w` and the weights
of the core along `θ'`. -/
noncomputable def coreMove (K : Core T J) (χ : Normalization) (θ θ' : K.Wt d) (h w : Matrix T d ℝ) :
    Matrix T J ℝ :=
  fderiv ℝ (K.val θ) (χ.map h) (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w)
    + K.dot θ (χ.map h) θ'

/-- **The motion of the arguments of the output gates** when the hidden state `h` moves by `w` and
the weights of the gates along `φ'`. -/
noncomputable def argMove (G : Gate J) (χ : Normalization) (φ φ' : G.Wt d) (h w : Matrix T d ℝ) :
    Matrix T J ℝ :=
  fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w * G.col φ + χ.map h * G.dotCol φ φ'

/-- **What the proof uses of the map `f` of the rows.** It is odd, and it takes a row with one entry
that is not zero to such a row. If it takes the motions `ϑ_k y` of all small rows of this kind to
`ϑ_k` times their images, then it does so for all rows. This holds for the identity. A normalization
satisfies the last condition only for `ϑ = 0`: "In Mamba-2 we also need that `o_k` does not
move." -/
structure SingleRow [DecidableEq J] (f : (J → ℝ) → J → ℝ) : Prop where
  odd : ∀ x, f (-x) = -f x
  single : ∀ (k : J) (y : ℝ) (l : J), l ≠ k → f (Pi.single k y) l = 0
  ride : ∀ ϑ : J → ℝ, (∀ k, ∀ᶠ y in 𝓝 (0 : ℝ),
      fderiv ℝ f (Pi.single k y) (Pi.single k (ϑ k * y)) k = ϑ k * f (Pi.single k y) k) →
    ∀ x, fderiv ℝ f x (fun j => ϑ j * x j) = fun j => ϑ j * f x j

/-- **What the proof uses of the weights of the first layer,** `θ` of its core, `φ` of its gates and
`Ω` in the place of `W_O`, with a row `y`. The arguments of the gates are positive at `y` and have
rates that tell them apart. Every channel depends on another token than its own. Some number of the
core depends on the row of another token along every row of `Ω`. The rows of `Ω` span the space, and
no two of them are parallel. The last condition gives `c = 0` in the step "The constant `c`". -/
structure WordWeights [DecidableEq T] (K : Core T J) (G : Gate J) (χ : Normalization) (θ : K.Wt d)
    (φ : G.Wt d) (Ω : Matrix J d ℝ) (y : d → ℝ) : Prop where
  pos : ∀ j, 0 < (y ᵥ* G.col φ) j
  rates : LinearIndependent ℚ (y ᵥ* G.col φ)
  varies : ∀ j, ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j ≠ K.val θ v' t j
  sees : ∃ (t s : T) (j : J), s ≠ t ∧ ∀ k, ∃ h : Matrix T d ℝ,
    fderiv ℝ (fun h => K.val θ (χ.map h) t j) h (rowAt s (Ω k)) ≠ 0
  apart : ∀ j k, j ≠ k → LinearIndependent ℝ ![Ω j, Ω k]
  span : ∀ x : d → ℝ, (∀ k, Ω k ⬝ᵥ x = 0) → x = 0
  centered : ∀ (c : d → ℝ) (Z : Matrix d d ℝ) (θ' : K.Wt d) (φ' : G.Wt d) (ϑ : J → ℝ),
    (∀ h : Matrix T d ℝ, argMove G χ φ φ' h ((Matrix.of fun _ => c) + h * Z) = 0) →
    (∀ (h : Matrix T d ℝ) (t : T) (j : J),
      coreMove K χ θ θ' h ((Matrix.of fun _ => c) + h * Z) t j = ϑ j * K.val θ (χ.map h) t j) →
    c = 0

section Helpers

/-! ### Helpers: the map of the rows at rows with one entry -/

section OneEntry

variable [DecidableEq J] {m : ℝ → (J → ℝ) → J → ℝ}

/-- The entry `k` of the image of a row with the only entry `y` at `k`. -/
private noncomputable def one (f : (J → ℝ) → J → ℝ) (k : J) (y : ℝ) : ℝ := f (Pi.single k y) k

/-- The derivative of `one f k`. -/
private noncomputable def oneD (f : (J → ℝ) → J → ℝ) (k : J) (y : ℝ) : ℝ :=
  fderiv ℝ f (Pi.single k y) (Pi.single k 1) k

omit [Fintype J] in
/-- The image of a row with one entry. -/
private theorem map_single {f : (J → ℝ) → J → ℝ} (hf : SingleRow f) (k : J) (y : ℝ) :
    f (Pi.single k y) = Pi.single k (one f k y) := by
  funext l
  by_cases hl : l = k
  · subst hl
    rw [Pi.single_eq_same, one]
  · rw [Pi.single_eq_of_ne hl, hf.single k y l hl]

/-- The motion of the image of a row with one entry. -/
private theorem fderiv_single (hm : RowMap m) (k : J) (y x : ℝ) :
    fderiv ℝ (m 1) (Pi.single k y) (Pi.single k x) = Pi.single k (x * oneD (m 1) k y) := by
  funext l
  by_cases hl : l = k
  · subst hl
    have h1 : (Pi.single l x : J → ℝ) = x • Pi.single l 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Pi.single_eq_same, h1, map_smul, oneD, Pi.smul_apply, smul_eq_mul]
  · rw [Pi.single_eq_of_ne hl, hm.single k y x l hl]

/-- The derivative of `one` is not zero. -/
private theorem oneD_ne_zero (hm : RowMap m) (k : J) (y : ℝ) : oneD (m 1) k y ≠ 0 := by
  intro h
  have h1 := fderiv_single hm k y 1
  rw [h, mul_zero, Pi.single_zero] at h1
  have h2 := congrFun (hm.injective _ (h1.trans (map_zero _).symm)) k
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- The function `one` has the derivative `oneD`. -/
private theorem hasDerivAt_one (hm : RowMap m) (k : J) (y : ℝ) :
    HasDerivAt (one (m 1) k) (oneD (m 1) k y) y := by
  have h1 : HasDerivAt (fun y : ℝ => (Pi.single k y : J → ℝ)) (Pi.single k 1) y := by
    refine hasDerivAt_pi.2 fun l => ?_
    by_cases hl : l = k
    · subst hl
      simp only [Pi.single_eq_same]
      exact hasDerivAt_id y
    · simp only [Pi.single_eq_of_ne hl]
      exact hasDerivAt_const y 0
  have h2 := (hm.analytic_one (Pi.single k y) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  exact hasDerivAt_pi.1 (h2.comp_hasDerivAt y h1) k

/-- The function `oneD` is continuous. -/
private theorem continuous_oneD (hm : RowMap m) (k : J) : Continuous (oneD (m 1) k) := by
  have h1 : Continuous (fderiv ℝ (m 1)) := continuousOn_univ.1 hm.analytic_one.fderiv.continuousOn
  have h2 : Continuous fun y : ℝ => (Pi.single k y : J → ℝ) :=
    continuous_single (A := fun _ : J => ℝ) k
  exact (continuous_apply k).comp ((h1.comp h2).clm_apply continuous_const)

omit [Fintype J] in
/-- The function `one` is odd. -/
private theorem one_neg {f : (J → ℝ) → J → ℝ} (hf : SingleRow f) (k : J) (y : ℝ) :
    one f k (-y) = -one f k y := by
  rw [one, Pi.single_neg, hf.odd]
  rfl

omit [Fintype J] in
/-- The function `one` vanishes at `0`. -/
private theorem one_zero {f : (J → ℝ) → J → ℝ} (hf : SingleRow f) (k : J) : one f k 0 = 0 := by
  have h1 := one_neg hf k 0
  rw [neg_zero] at h1
  linarith

/-- The derivative of the odd function `one` is even. -/
private theorem oneD_neg (hm : RowMap m) (hf : SingleRow (m 1)) (k : J) (y : ℝ) :
    oneD (m 1) k (-y) = oneD (m 1) k y := by
  have h1 := (hasDerivAt_one hm k (-y)).scomp y (hasDerivAt_neg y)
  have h2 : (one (m 1) k ∘ Neg.neg) = fun y => -one (m 1) k y := funext fun y => one_neg hf k y
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_one hm k y).neg
  simpa using h3

/-- The function `one` is continuous at `0`, where it vanishes. -/
private theorem tendsto_one (hm : RowMap m) (hf : SingleRow (m 1)) (k : J) :
    Tendsto (one (m 1) k) (𝓝 0) (𝓝 0) := by
  have h1 := (hasDerivAt_one hm k 0).continuousAt
  rwa [ContinuousAt, one_zero hf] at h1

/-- Near `0` the function `one` vanishes only there. -/
private theorem one_ne_zero' (hm : RowMap m) (k : J) :
    ∀ᶠ y in 𝓝[≠] (0 : ℝ), one (m 1) k y ≠ 0 := by
  have h1 := (hasDerivAt_one hm k 0).eventually_ne (oneD_ne_zero hm k 0) (c := 0)
  exact h1

end OneEntry

/-! ### Helpers: one gate -/

/-- **Equation (7) for one gate with small numbers:** the number `ς` that gives the value `f` tends
to zero with `f`. -/
private theorem exists_small (a : Act) {z p : ℝ} (hz : z ≠ 0) (hp : p ≠ 0) :
    ∃ S : ℝ → ℝ, Tendsto S (𝓝 0) (𝓝 0) ∧ ∀ f, a.level z (S f) * p = f ∧
      ∀ z' p', a.slope 1 z (S f) * (z' * p) + a.level z (S f) * p'
        = (p' / p + z' * a.lin z) * f - z' * a.quad z / p * f ^ 2 := by
  have h0 : ∀ b : ℝ, Tendsto (fun f : ℝ => f / b) (𝓝 0) (𝓝 0) := fun b => by
    have h1 : Continuous fun f : ℝ => f / b := continuous_id.div_const b
    simpa using h1.tendsto 0
  cases a with
  | sigmoid =>
    refine ⟨fun f => f / p, h0 p, fun f => ⟨div_mul_cancel₀ f hp, fun z' p' => ?_⟩⟩
    simp only [Act.slope, Act.level, Act.lin, Act.quad]
    field_simp
    ring
  | silu =>
    refine ⟨fun f => f / (z * p), h0 _, fun f => ⟨?_, fun z' p' => ?_⟩⟩
    · simp only [Act.level]
      field_simp
    · simp only [Act.slope, Act.level, Act.lin, Act.quad]
      field_simp
      ring

/-- The value of a gate is continuous in its number, and zero for `ς = 0`. -/
private theorem tendsto_level (a : Act) (z : ℝ) : Tendsto (a.level z) (𝓝 0) (𝓝 0) := by
  cases a
  · exact tendsto_id
  · have h1 : Continuous fun s : ℝ => z * s := continuous_const.mul continuous_id
    have h2 := h1.tendsto 0
    rw [mul_zero] at h2
    exact h2

/-! ### Helpers: the normalization row by row -/

/-- The normalization of one row. -/
private noncomputable def nrow : Normalization → (d → ℝ) → d → ℝ
  | .none, x => x
  | .rms ε, x => Skips.rmsRow ε x

omit [Fintype T] in
/-- A normalization acts on every row by itself. -/
private theorem map_eq_onRows (χ : Normalization) :
    (χ.map : Matrix T d ℝ → Matrix T d ℝ) = onRows (nrow χ) := by
  cases χ <;> rfl

/-- The normalization of one row is differentiable. -/
private theorem differentiableAt_nrow {χ : Normalization} (hχ : χ.Pos) (x : d → ℝ) :
    DifferentiableAt ℝ (nrow χ) x := by
  cases χ with
  | none => exact differentiableAt_id
  | rms ε =>
    exact (analyticAt_pi_iff.2 fun l => analyticAt_rmsRow (f := fun x : d → ℝ => x) hχ
      (fun l => analyticAt_pi_iff.1 analyticAt_id l) l).differentiableAt

/-- A row of the motion under a normalization depends only on the same row of the state and of its
motion. -/
private theorem fderiv_map_row {χ : Normalization} (hχ : χ.Pos) (h w : Matrix T d ℝ) (t : T) :
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w t = fderiv ℝ (nrow χ) (h t) (w t) := by
  rw [map_eq_onRows, (hasFDerivAt_onRows h fun t => differentiableAt_nrow hχ (h t)).fderiv]
  rfl

variable {K : Core T J} {G : Gate J} {a : Act} {χ : Normalization}

omit [Fintype T] [Fintype J] in
/-- The arguments of the gates at a token depend only on the row of this token. -/
private theorem arg_congr {h h' : Matrix T d ℝ} {t t' : T} (e : h t = h' t') (c : Matrix d J ℝ) :
    (χ.map h * c) t = (χ.map h' * c) t' := by
  show χ.map h t ᵥ* c = χ.map h' t' ᵥ* c
  rw [map_eq_onRows]
  show nrow χ (h t) ᵥ* c = nrow χ (h' t') ᵥ* c
  rw [e]

omit [Fintype J] in
/-- The motions of the arguments of the gates at a token depend only on the rows of this token. -/
private theorem argMove_congr (hχ : χ.Pos) (φ φ' : G.Wt d) {h h' w w' : Matrix T d ℝ} {t t' : T}
    (e : h t = h' t') (e' : w t = w' t') :
    argMove G χ φ φ' h w t = argMove G χ φ φ' h' w' t' := by
  have h1 : fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w t ᵥ* G.col φ
      = fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h' w' t' ᵥ* G.col φ := by
    rw [fderiv_map_row hχ, fderiv_map_row hχ, e, e']
  have h2 := arg_congr (χ := χ) e (G.dotCol φ φ')
  exact congrArg₂ (· + ·) h1 h2

/-- The motion of a number of the core, when the hidden state moves, is a derivative in the hidden
state. -/
private theorem fderiv_val_map (hχ : χ.Pos) (hK : K.Analytic) (θ : K.Wt d) (h w : Matrix T d ℝ)
    (t : T) (j : J) : fderiv ℝ (fun h : Matrix T d ℝ => K.val θ (χ.map h) t j) h w
      = fderiv ℝ (K.val θ) (χ.map h) (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w) t j := by
  have h1 : HasFDerivAt (χ.map : Matrix T d ℝ → Matrix T d ℝ) (fderiv ℝ χ.map h) h :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (K.val θ : Matrix T d ℝ → Matrix T J ℝ) (fderiv ℝ (K.val θ) (χ.map h))
      (χ.map h) := (hK.val_right θ _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h3 := h2.comp h h1
  have h4 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h3 t) j
  exact DFunLike.congr_fun h4.fderiv w

/-! ### Helpers: states with at most one open gate at every token -/

section OneGate

variable [DecidableEq J] {m : ℝ → (J → ℝ) → J → ℝ} {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ}
  {r : Rest T d}

/-- The gated number at a token `t` and a channel `k` with the number `s` of its gate. -/
private noncomputable def num (K : Core T J) (G : Gate J) (a : Act) (χ : Normalization)
    (θ : K.Wt d) (φ : G.Wt d) (h : Matrix T d ℝ) (t : T) (k : J) (s : ℝ) : ℝ :=
  a.level ((χ.map h * G.col φ) t k) s * K.val θ (χ.map h) t k

/-- The motion of this gated number when the hidden state moves by `w` and the weights along
`η'`. -/
private noncomputable def mov (K : Core T J) (G : Gate J) (a : Act) (χ : Normalization)
    (θ : K.Wt d) (φ : G.Wt d) (η' : K.Wt d × G.Wt d) (h w : Matrix T d ℝ) (t : T) (k : J)
    (s : ℝ) : ℝ :=
  a.slope 1 ((χ.map h * G.col φ) t k) s
      * (argMove G χ φ η'.2 h w t k * K.val θ (χ.map h) t k)
    + a.level ((χ.map h * G.col φ) t k) s * coreMove K χ θ η'.1 h w t k

omit [Fintype T] [Fintype J] in
/-- The gated numbers when at every token only one gate is open. -/
private theorem gatedVal_row (h : Matrix T d ℝ) (κ : T → J) (σ : T → ℝ) (t : T) :
    gatedVal K G a θ φ (χ.map h) (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) t
      = Pi.single (κ t) (num K G a χ θ φ h t (κ t) (σ t)) := by
  funext l
  show a.level ((χ.map h * G.col φ) t l) ((Pi.single (κ t) (σ t) : J → ℝ) l)
    * K.val θ (χ.map h) t l = _
  by_cases hl : l = κ t
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, a.level_zero, zero_mul]

omit [Fintype T] [Fintype J] in
/-- The motions of the gated numbers when at every token only one gate is open. -/
private theorem gatedMove_row (η' : K.Wt d × G.Wt d) (h w : Matrix T d ℝ) (κ : T → J) (σ : T → ℝ)
    (t : T) :
    gatedMove K G a θ φ 1 (χ.map h) (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2)
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, η') t
      = Pi.single (κ t) (mov K G a χ θ φ η' h w t (κ t) (σ t)) := by
  funext l
  have h1 : gatedMove K G a θ φ 1 (χ.map h) (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2)
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, η') t l
      = a.slope 1 ((χ.map h * G.col φ) t l) ((Pi.single (κ t) (σ t) : J → ℝ) l)
          * (argMove G χ φ η'.2 h w t l * K.val θ (χ.map h) t l)
        + 1 * (a.level ((χ.map h * G.col φ) t l) ((Pi.single (κ t) (σ t) : J → ℝ) l)
          * coreMove K χ θ η'.1 h w t l) := rfl
  rw [h1, one_mul]
  by_cases hl : l = κ t
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, a.level_zero, a.slope_zero, zero_mul,
      zero_mul, add_zero]

omit [Fintype T] in
/-- The state after the layer when at every token only one gate is open. -/
private theorem skipOut_row (hf : SingleRow (m 1)) (h : Matrix T d ℝ) (κ : T → J) (σ : T → ℝ)
    (t : T) :
    skipOut K G a m χ θ φ Ω (1, h, fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) t
      = h t + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • Ω (κ t) := by
  show h t + (m 1 (gatedVal K G a θ φ (χ.map h)
    (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) t)) ᵥ* Ω = _
  rw [gatedVal_row, map_single hf, single_vecMul]
  rfl

omit [Fintype T] in
/-- The motion of the state after the layer when at every token only one gate is open. -/
private theorem skipMove_row (hm : RowMap m) (hf : SingleRow (m 1))
    (η : (K.Wt d × G.Wt d) × Matrix J d ℝ) (h w : Matrix T d ℝ) (κ : T → J) (σ : T → ℝ) (t : T) :
    skipMove K G a m χ θ φ Ω (1, h, fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) (w, η) t
      = w t + ((mov K G a χ θ φ η.1 h w t (κ t) (σ t)
            * oneD (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t))) • Ω (κ t)
          + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • η.2 (κ t)) := by
  show (1 : ℝ) • w t + ((fderiv ℝ (m 1) (gatedVal K G a θ φ (χ.map h)
        (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) t)
      (gatedMove K G a θ φ 1 (χ.map h) (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2)
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, η.1) t)) ᵥ* Ω
    + (1 : ℝ) • ((m 1 (gatedVal K G a θ φ (χ.map h)
        (fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2) t)) ᵥ* η.2)) = _
  rw [gatedVal_row, gatedMove_row, map_single hf, fderiv_single hm, single_vecMul, single_vecMul,
    one_smul, one_smul]
  rfl

/-- **The equation for one open gate at every token** (steps "Closed gates" and "One open gate"):
the state determines its motion. -/
private def Flat (K : Core T J) (G : Gate J) (a : Act) (m : ℝ → (J → ℝ) → J → ℝ)
    (χ : Normalization) (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ)
    (η : (K.Wt d × G.Wt d) × Matrix J d ℝ) (Q : Set (d → ℝ)) (ρ : ℝ)
    (δ : (d → ℝ) → (J → ℝ) → d → ℝ) : Prop :=
  ∀ (h : Matrix T d ℝ) (κ : T → J) (σ : T → ℝ), (∀ t, h t ∈ Q) → (∀ t, |σ t| < ρ) →
    (∀ t, h t + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • Ω (κ t) ∈ Q) → ∀ t,
      δ (h t) (Pi.single (κ t) (σ t))
          + ((mov K G a χ θ φ η.1 h (Matrix.of fun s => δ (h s) (Pi.single (κ s) (σ s)))
                t (κ t) (σ t) * oneD (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t))) • Ω (κ t)
            + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • η.2 (κ t))
        = δ (h t + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • Ω (κ t)) 0

variable {η : (K.Wt d × G.Wt d) × Matrix J d ℝ} {u : r.U} {Q : Set (d → ℝ)} {ρ : ℝ}
  {δ : (d → ℝ) → (J → ℝ) → d → ℝ}

omit [Fintype T] in
/-- **Closed gates:** with all gates closed the later part of the network does not see the motion
`δ(e, 0)` of the words. -/
private theorem closed_gates [Nonempty J] (hm : RowMap m) (hf : SingleRow (m 1)) (hρ : 0 < ρ)
    (hflat : ∀ (h : Matrix T d ℝ) (ς : T × J → ℝ), (∀ t, h t ∈ Q) →
      (∀ i, |ς i| < ρ) → skipMap K G a m χ θ φ Ω r (1, h, ς)
        (Matrix.of fun t => δ (h t) fun j => ς (t, j), η, u) = 0)
    {h : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q) :
    fderiv ℝ r.B h (Matrix.of fun t => δ (h t) 0) + r.R h u = 0 := by
  obtain ⟨k⟩ := ‹Nonempty J›
  have h1 := hflat h (fun i => (Pi.single k 0 : J → ℝ) i.2) hh fun i => by
    rw [Pi.single_zero, Pi.zero_apply, abs_zero]
    exact hρ
  have e0 : ∀ t, num K G a χ θ φ h t k 0 = 0 := fun t => by rw [num, a.level_zero, zero_mul]
  have e1 : skipOut K G a m χ θ φ Ω (1, h, fun i => (Pi.single k 0 : J → ℝ) i.2) = h :=
    funext fun t => by
      refine (skipOut_row hf h (fun _ => k) (fun _ => 0) t).trans ?_
      rw [e0, one_zero hf, zero_smul, add_zero]
  have e2 : skipMove K G a m χ θ φ Ω (1, h, fun i => (Pi.single k 0 : J → ℝ) i.2)
      (Matrix.of fun t => δ (h t) fun j => (Pi.single k 0 : J → ℝ) j, η)
        = Matrix.of fun t => δ (h t) 0 := funext fun t => by
    refine (skipMove_row hm hf η h _ (fun _ => k) (fun _ => 0) t).trans ?_
    rw [e0, one_zero hf, zero_smul, add_zero, mov, a.level_zero, a.slope_zero, zero_mul, zero_mul,
      add_zero, zero_mul, zero_smul, add_zero]
    show δ (h t) (Pi.single k 0) = δ (h t) 0
    rw [Pi.single_zero]
  have h2 : fderiv ℝ r.B (skipOut K G a m χ θ φ Ω (1, h, fun i => (Pi.single k 0 : J → ℝ) i.2))
      (skipMove K G a m χ θ φ Ω (1, h, fun i => (Pi.single k 0 : J → ℝ) i.2)
        (Matrix.of fun t => δ (h t) fun j => (Pi.single k 0 : J → ℝ) j, η))
      + (1 : ℝ) • r.R (skipOut K G a m χ θ φ Ω (1, h, fun i => (Pi.single k 0 : J → ℝ) i.2)) u
        = 0 := h1
  rw [e2, e1, one_smul] at h2
  exact h2

omit [Fintype T] in
/-- **The state determines its motion,** for one open gate at every token. -/
private theorem flat_of_skipMap [Nonempty J] (hm : RowMap m) (hf : SingleRow (m 1)) (hρ : 0 < ρ)
    (hinj : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Q) → Function.Injective (fderiv ℝ r.B h))
    (hflat : ∀ (h : Matrix T d ℝ) (ς : T × J → ℝ), (∀ t, h t ∈ Q) →
      (∀ i, |ς i| < ρ) → skipMap K G a m χ θ φ Ω r (1, h, ς)
        (Matrix.of fun t => δ (h t) fun j => ς (t, j), η, u) = 0) :
    Flat K G a m χ θ φ Ω η Q ρ δ := by
  intro h κ σ hh hσ h1 t
  set ς : T × J → ℝ := fun i => (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2 with hς
  have e1 : ∀ t, skipOut K G a m χ θ φ Ω (1, h, ς) t
      = h t + one (m 1) (κ t) (num K G a χ θ φ h t (κ t) (σ t)) • Ω (κ t) := skipOut_row hf h κ σ
  have h2 : fderiv ℝ r.B (skipOut K G a m χ θ φ Ω (1, h, ς))
      (skipMove K G a m χ θ φ Ω (1, h, ς) (Matrix.of fun t => δ (h t) fun j => ς (t, j), η))
      + (1 : ℝ) • r.R (skipOut K G a m χ θ φ Ω (1, h, ς)) u = 0 := by
    refine hflat h ς hh fun i => ?_
    by_cases hi : i.2 = κ i.1
    · have e : ς i = σ i.1 := by
        show (Pi.single (κ i.1) (σ i.1) : J → ℝ) i.2 = _
        rw [hi, Pi.single_eq_same]
      rw [e]
      exact hσ _
    · have e : ς i = 0 := Pi.single_eq_of_ne hi _
      rw [e, abs_zero]
      exact hρ
  have hgood : ∀ t, skipOut K G a m χ θ φ Ω (1, h, ς) t ∈ Q := fun t => by
    rw [e1]
    exact h1 t
  have h3 := closed_gates hm hf hρ hflat hgood
  rw [one_smul] at h2
  have h4 := hinj _ hgood (add_right_cancel (h2.trans h3.symm))
  have h5 := congrFun h4 t
  have h6 : skipMove K G a m χ θ φ Ω (1, h, ς)
      (Matrix.of fun t => δ (h t) fun j => ς (t, j), η) t = _ := skipMove_row hm hf η h _ κ σ t
  rw [h6] at h5
  refine h5.trans ?_
  show δ (skipOut K G a m χ θ φ Ω (1, h, ς) t) 0 = _
  rw [e1]

omit [Fintype T] [Fintype J] [DecidableEq J] in
/-- The gated number is small when the number of its gate is. -/
private theorem tendsto_num (h : Matrix T d ℝ) (t : T) (k : J) :
    Tendsto (num K G a χ θ φ h t k) (𝓝 0) (𝓝 0) := by
  have h1 := (tendsto_level a ((χ.map h * G.col φ) t k)).mul_const (K.val θ (χ.map h) t k)
  rwa [zero_mul] at h1

omit [Fintype T] in
/-- A gate with a small number moves the row of its token only a little. -/
private theorem small_gate (hm : RowMap m) (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q)
    {h : Matrix T d ℝ} {t : T} (hh : h t ∈ Q) (k : J) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| < ρ ∧
      h t + one (m 1) k (num K G a χ θ φ h t k σ) • Ω k ∈ Q := by
  have h1 : ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with σ hσ
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hσ
  have h2 : Tendsto (fun σ => h t + one (m 1) k (num K G a χ θ φ h t k σ) • Ω k) (𝓝 0)
      (𝓝 (h t)) := by
    have h3 := ((((tendsto_one hm hf k).comp (tendsto_num (K := K) (G := G) (a := a) (χ := χ)
      (θ := θ) (φ := φ) h t k)).smul_const (Ω k)).const_add (h t))
    rwa [zero_smul, add_zero] at h3
  exact h1.and (h2.eventually (hQ.mem_nhds hh))

omit [Fintype T] in
/-- **One open gate** (R1): the equation for one open gate with a small number `σ`. -/
private theorem Flat.one_gate [DecidableEq T] (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hm : RowMap m)
    (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q) {h : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q)
    (t : T) (k : J) : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ)
          + ((mov K G a χ θ φ η.1 h
              (Matrix.of fun s => δ (h s) (Pi.single k (if s = t then σ else 0))) t k σ
                * oneD (m 1) k (num K G a χ θ φ h t k σ)) • Ω k
            + one (m 1) k (num K G a χ θ φ h t k σ) • η.2 k)
        = δ (h t + one (m 1) k (num K G a χ θ φ h t k σ) • Ω k) 0 := by
  filter_upwards [small_gate (K := K) (G := G) (a := a) (χ := χ) (θ := θ) (φ := φ) (Ω := Ω)
    hm hf hρ hQ (hh t) k] with σ hσ
  have h1 := hF h (fun _ => k) (fun s => if s = t then σ else 0) hh (fun s => ?_) (fun s => ?_) t
  · rw [ite_eq_left rfl] at h1
    exact h1
  · by_cases hs : s = t
    · rw [ite_eq_left hs]
      exact hσ.1
    · rw [ite_eq_right hs, abs_zero]
      exact hρ
  · by_cases hs : s = t
    · rw [ite_eq_left hs, hs]
      exact hσ.2
    · rw [ite_eq_right hs, num, a.level_zero, zero_mul, one_zero hf, zero_smul, add_zero]
      exact hh s

omit [Fintype T] in
/-- **The motion of a word changes by a multiple of `ω_k`** when only its gate `k` opens a little,
if two states with this word at the token `t` have different numbers `p_tk`. -/
private theorem Flat.mod_row [DecidableEq T] (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hm : RowMap m)
    (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q) {h h' : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q)
    (hh' : ∀ t, h' t ∈ Q) {t : T} (he : h' t = h t) {k : J} (hz : (χ.map h * G.col φ) t k ≠ 0)
    (hlt : |K.val θ (χ.map h') t k| < |K.val θ (χ.map h) t k|)
    (hδ : ContinuousAt (fun e => δ e 0) (h t)) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ∃ τ : ℝ, δ (h t) (Pi.single k σ) = δ (h t) 0 + τ • Ω k := by
  set S : Submodule ℝ (d → ℝ) := Submodule.span ℝ {Ω k}
  set N : ℝ → d → ℝ := fun x => δ (h t + one (m 1) k x • Ω k) 0 - one (m 1) k x • η.2 k with hN
  have hS : ∀ x : ℝ, x • Ω k ∈ S := fun x => S.smul_mem x (Submodule.mem_span_singleton_self _)
  -- modulo `ω_k` the motion is `N(y)` with the gated number `y`, at both states
  have a1 : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ) - N (num K G a χ θ φ h t k σ) ∈ S := by
    filter_upwards [hF.one_gate hm hf hρ hQ hh t k] with σ hσ
    rw [hN]
    dsimp only
    rw [← hσ, show ∀ A B C : d → ℝ, A - (A + (B + C) - C) = -B from fun A B C => by abel,
      ← neg_smul]
    exact hS _
  have a2 : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ) - N (num K G a χ θ φ h' t k σ) ∈ S := by
    filter_upwards [hF.one_gate hm hf hρ hQ hh' t k] with σ hσ
    rw [he] at hσ
    rw [hN]
    dsimp only
    rw [← hσ, show ∀ A B C : d → ℝ, A - (A + (B + C) - C) = -B from fun A B C => by abel,
      ← neg_smul]
    exact hS _
  -- so `N(x)` and `N(q x)` agree modulo `ω_k`, with `|q| < 1`
  have hp : K.val θ (χ.map h) t k ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt hlt)
  set q := K.val θ (χ.map h') t k / K.val θ (χ.map h) t k with hq
  have hq1 : |q| < 1 := by
    rw [hq, abs_div, div_lt_one (abs_pos.2 hp)]
    exact hlt
  obtain ⟨s, hs, hs'⟩ := exists_small a hz hp
  have a3 : ∀ᶠ x in 𝓝 (0 : ℝ), N x - N (q * x) ∈ S := by
    filter_upwards [hs.eventually a1, hs.eventually a2] with x h1 h2
    have e1 : num K G a χ θ φ h t k (s x) = x := (hs' x).1
    have e2 : num K G a χ θ φ h' t k (s x) = q * x := by
      have e3 : (χ.map h' * G.col φ) t k = (χ.map h * G.col φ) t k :=
        congrFun (arg_congr he (G.col φ)) k
      have e4 : a.level ((χ.map h * G.col φ) t k) (s x) = x / K.val θ (χ.map h) t k :=
        eq_div_of_mul_eq hp e1
      rw [num, e3, e4, hq]
      ring
    rw [e1] at h1
    rw [e2] at h2
    have h3 := S.sub_mem h2 h1
    rwa [sub_sub_sub_cancel_left] at h3
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 a3
  have a4 : ∀ (n : ℕ) (x : ℝ), |x| < ε → N x - N (q ^ n * x) ∈ S := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, one_mul, sub_self]
      exact S.zero_mem
    | succ n ih =>
      intro x hx
      have h1 : |q ^ n * x| < ε := by
        rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ (abs_nonneg q) hq1.le)).trans_lt hx
      have h2 := hball (y := q ^ n * x) (by rwa [Real.dist_eq, sub_zero])
      have h3 := S.add_mem (ih x hx) h2
      rwa [sub_add_sub_cancel, ← mul_assoc, ← pow_succ'] at h3
  -- in the limit `N(x)` agrees with `N(0) = δ(e, 0)`
  have hN0 : N 0 = δ (h t) 0 := by
    rw [hN]
    dsimp only
    rw [one_zero hf, zero_smul, zero_smul, add_zero, sub_zero]
  have hNc : ContinuousAt N 0 := by
    have h1 := (hasDerivAt_one hm k 0).continuousAt
    refine ContinuousAt.sub (ContinuousAt.comp_of_eq (g := fun e => δ e 0) hδ
      (continuousAt_const.add (h1.smul continuousAt_const)) ?_) (h1.smul continuousAt_const)
    rw [one_zero hf, zero_smul, add_zero]
  have a5 : ∀ x : ℝ, |x| < ε → N x - N 0 ∈ S := by
    intro x hx
    have h1 : Tendsto (fun n : ℕ => q ^ n * x) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq1).mul_const x
      rwa [zero_mul] at h2
    have h2 : Tendsto (fun n : ℕ => N x - N (q ^ n * x)) atTop (𝓝 (N x - N 0)) :=
      (hNc.tendsto.comp h1).const_sub (N x)
    exact S.isClosed_of_finiteDimensional.mem_of_tendsto h2
      (Eventually.of_forall fun n => a4 n x hx)
  have a6 : ∀ᶠ σ in 𝓝 (0 : ℝ), |num K G a χ θ φ h t k σ| < ε := by
    have h1 := (tendsto_num (K := K) (G := G) (a := a) (χ := χ) (θ := θ) (φ := φ) h t k).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hε)
    filter_upwards [h1] with σ hσ
    rwa [Real.dist_eq, sub_zero] at hσ
  filter_upwards [a1, a6] with σ h1 h2
  have h3 := S.add_mem h1 (a5 _ h2)
  rw [sub_add_sub_cancel, hN0] at h3
  obtain ⟨τ, hτ⟩ := Submodule.mem_span_singleton.1 h3
  exact ⟨τ, by rw [hτ, add_sub_cancel]⟩

/-- **The motion of a word does not change when its gate `k` opens a little,** if some number of the
core at another token depends on this word along `ω_k`. -/
private theorem Flat.word_still [DecidableEq T] (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hχ : χ.Pos)
    (hK : K.Analytic) (hm : RowMap m) (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q)
    {H : Matrix T d ℝ} (hH : ∀ t, H t ∈ Q) {s t : T} (hst : s ≠ t) {j k : J} (hΩ : Ω j ≠ 0)
    (hz : (χ.map H * G.col φ) t j ≠ 0)
    (hD : fderiv ℝ (fun h => K.val θ (χ.map h) t j) H (rowAt s (Ω k)) ≠ 0)
    (hτ : ∀ᶠ σ in 𝓝 (0 : ℝ), ∃ τ : ℝ, δ (H s) (Pi.single k σ) = δ (H s) 0 + τ • Ω k) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), δ (H s) (Pi.single k σ) = δ (H s) 0 := by
  have hs1 : ∀ t k, ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| < ρ ∧
      H t + one (m 1) k (num K G a χ θ φ H t k σ) • Ω k ∈ Q := fun t k =>
    small_gate hm hf hρ hQ (hH t) k
  -- a small number `σ' ≠ 0` of the gate `j` at `t`
  obtain ⟨σ', hσ', hσ0⟩ := (((hs1 t j).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hσ0' : σ' ≠ 0 := hσ0
  filter_upwards [hs1 s k, hτ] with σ hσ hτ
  obtain ⟨τ, hτ⟩ := hτ
  -- the gate `j` at `t` is open, and the gate `k` at `s` has the number `x`
  have key : ∀ x : ℝ, |x| < ρ ∧ H s + one (m 1) k (num K G a χ θ φ H s k x) • Ω k ∈ Q →
      ∃ w : Matrix T d ℝ, w s = δ (H s) (Pi.single k x) ∧ w t = δ (H t) (Pi.single j σ') ∧
        (∀ i, i ≠ s → i ≠ t → w i = δ (H i) 0) ∧
        w t + ((mov K G a χ θ φ η.1 H w t j σ' * oneD (m 1) j (num K G a χ θ φ H t j σ')) • Ω j
            + one (m 1) j (num K G a χ θ φ H t j σ') • η.2 j)
          = δ (H t + one (m 1) j (num K G a χ θ φ H t j σ') • Ω j) 0 := by
    intro x hx
    obtain ⟨κ, hκs, hκt⟩ : ∃ κ : T → J, κ s = k ∧ κ t = j :=
      ⟨fun i => if i = s then k else j, ite_eq_left rfl, ite_eq_right hst.symm⟩
    obtain ⟨y, hys, hyt, hy⟩ : ∃ y : T → ℝ, y s = x ∧ y t = σ' ∧
        ∀ i, i ≠ s → i ≠ t → y i = 0 :=
      ⟨fun i => if i = s then x else if i = t then σ' else 0, ite_eq_left rfl,
        (ite_eq_right hst.symm).trans (ite_eq_left rfl),
          fun i h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)⟩
    have hcases : ∀ i, |y i| < ρ ∧
        H i + one (m 1) (κ i) (num K G a χ θ φ H i (κ i) (y i)) • Ω (κ i) ∈ Q := by
      intro i
      by_cases h1 : i = s
      · rw [h1, hκs, hys]
        exact hx
      · by_cases h2 : i = t
        · rw [h2, hκt, hyt]
          exact hσ'
        · rw [hy i h1 h2, abs_zero, num, a.level_zero, zero_mul, one_zero hf, zero_smul, add_zero]
          exact ⟨hρ, hH i⟩
    have h1 := hF H κ y hH (fun i => (hcases i).1) (fun i => (hcases i).2) t
    refine ⟨Matrix.of fun i => δ (H i) (Pi.single (κ i) (y i)), ?_, ?_, fun i h2 h3 => ?_, ?_⟩
    · show δ (H s) (Pi.single (κ s) (y s)) = _
      rw [hκs, hys]
    · show δ (H t) (Pi.single (κ t) (y t)) = _
      rw [hκt, hyt]
    · show δ (H i) (Pi.single (κ i) (y i)) = _
      rw [hy i h2 h3, Pi.single_zero]
    · rw [hκt, hyt] at h1
      refine Eq.trans ?_ h1
      show δ (H t) (Pi.single (κ t) (y t)) + _ = _
      rw [hκt, hyt]
  obtain ⟨w₁, e1s, e1t, e1, h1⟩ := key σ hσ
  obtain ⟨w₂, e2s, e2t, e2, h2⟩ := key 0 (hs1 s k).self_of_nhds
  rw [Pi.single_zero] at e2s
  -- the gated number at `(t, j)` has the same motion in both cases
  have e3 : w₁ t = w₂ t := e1t.trans e2t.symm
  have h3 := h1.trans h2.symm
  rw [e3] at h3
  have h4 := smul_left_injective ℝ hΩ (add_right_cancel (add_left_cancel h3))
  have h5 := mul_right_cancel₀ (oneD_ne_zero hm j _) h4
  -- so the number of the core has the same motion
  have e4 : argMove G χ φ η.1.2 H w₁ t j = argMove G χ φ η.1.2 H w₂ t j :=
    congrFun (argMove_congr hχ φ η.1.2 rfl e3) j
  rw [mov, mov, e4] at h5
  have h6 := mul_left_cancel₀ (a.level_ne_zero hz hσ0') (add_left_cancel h5)
  have h7 : ∀ w, coreMove K χ θ η.1.1 H w t j
      = fderiv ℝ (fun h => K.val θ (χ.map h) t j) H w + K.dot θ (χ.map H) η.1.1 t j := fun w => by
    rw [fderiv_val_map hχ hK]
    rfl
  rw [h7, h7] at h6
  have h8 : w₁ - w₂ = τ • rowAt s (Ω k) := by
    funext i
    show w₁ i - w₂ i = τ • (if i = s then Ω k else 0)
    by_cases h9 : i = s
    · rw [ite_eq_left h9, h9, e1s, e2s, hτ, add_sub_cancel_left]
    · rw [ite_eq_right h9, smul_zero, sub_eq_zero]
      by_cases h10 : i = t
      · rw [h10, e3]
      · rw [e1 i h9 h10, e2 i h9 h10]
  have h9 := sub_eq_zero.2 (add_right_cancel h6)
  rw [← map_sub, h8, map_smul, smul_eq_mul] at h9
  rw [hτ, (mul_eq_zero.1 h9).resolve_right hD, zero_smul, add_zero]

omit [Fintype T] in
/-- **One open gate, when the word does not feel it:** the equation without unknown words. -/
private theorem Flat.still_gate (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hm : RowMap m)
    (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q) {h : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q)
    {t : T} {k : J}
    (hstill : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ) = δ (h t) 0) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) 0
          + ((mov K G a χ θ φ η.1 h (Matrix.of fun s => δ (h s) 0) t k σ
                * oneD (m 1) k (num K G a χ θ φ h t k σ)) • Ω k
            + one (m 1) k (num K G a χ θ φ h t k σ) • η.2 k)
        = δ (h t + one (m 1) k (num K G a χ θ φ h t k σ) • Ω k) 0 := by
  classical
  filter_upwards [hF.one_gate hm hf hρ hQ hh t k, hstill] with σ h1 h2
  have e : (Matrix.of fun s => δ (h s) (Pi.single k (if s = t then σ else 0)))
      = (Matrix.of fun s => δ (h s) 0 : Matrix T d ℝ) := by
    funext s
    show δ (h s) (Pi.single k (if s = t then σ else 0)) = δ (h s) 0
    by_cases hs : s = t
    · rw [ite_eq_left hs, hs, h2]
    · rw [ite_eq_right hs, Pi.single_zero]
  rwa [e, h2] at h1

/-- **The equation without unknown words** at two states with the same word at the token `t`: the
argument of the gate does not move, and the motion of the word along `ω_k` is known. -/
private theorem Flat.no_arg (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hχ : χ.Pos) (hm : RowMap m)
    (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q) {h h' : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q)
    (hh' : ∀ t, h' t ∈ Q) {t : T} (he : h' t = h t) {k : J} (hΩ : Ω k ≠ 0)
    (hz : (χ.map h * G.col φ) t k ≠ 0) (hp' : K.val θ (χ.map h') t k ≠ 0)
    (hlt : |K.val θ (χ.map h') t k| < |K.val θ (χ.map h) t k|)
    (hstill : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ) = δ (h t) 0) :
    argMove G χ φ η.1.2 h (Matrix.of fun s => δ (h s) 0) t k = 0 ∧ ∃ ϑ : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      δ (h t + one (m 1) k x • Ω k) 0
        = δ (h t) 0 + (one (m 1) k x • η.2 k + (ϑ * x * oneD (m 1) k x) • Ω k) := by
  have hp : K.val θ (χ.map h) t k ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt hlt)
  have hz' : (χ.map h' * G.col φ) t k = (χ.map h * G.col φ) t k :=
    congrFun (arg_congr he (G.col φ)) k
  have hA : argMove G χ φ η.1.2 h' (Matrix.of fun s => δ (h' s) 0) t k
      = argMove G χ φ η.1.2 h (Matrix.of fun s => δ (h s) 0) t k :=
    congrFun (argMove_congr hχ φ η.1.2 he (congrArg (fun e => δ e 0) he)) k
  -- the equation as a function of the gated number `x`
  have key : ∀ g : Matrix T d ℝ, (∀ t, g t ∈ Q) → g t = h t → K.val θ (χ.map g) t k ≠ 0 →
      (χ.map g * G.col φ) t k ≠ 0 → ∀ᶠ x in 𝓝 (0 : ℝ), δ (h t) 0
        + ((((coreMove K χ θ η.1.1 g (Matrix.of fun s => δ (g s) 0) t k / K.val θ (χ.map g) t k
              + argMove G χ φ η.1.2 g (Matrix.of fun s => δ (g s) 0) t k
                * a.lin ((χ.map g * G.col φ) t k)) * x
            - argMove G χ φ η.1.2 g (Matrix.of fun s => δ (g s) 0) t k
                * a.quad ((χ.map g * G.col φ) t k) / K.val θ (χ.map g) t k * x ^ 2)
              * oneD (m 1) k x) • Ω k + one (m 1) k x • η.2 k)
        = δ (h t + one (m 1) k x • Ω k) 0 := by
    intro g hg hgt hpg hzg
    obtain ⟨s, hs, hs'⟩ := exists_small a hzg hpg
    have h1 := hF.still_gate hm hf hρ hQ hg (t := t) (k := k) (by rw [hgt]; exact hstill)
    filter_upwards [hs.eventually h1] with x hx
    have e1 : num K G a χ θ φ g t k (s x) = x := (hs' x).1
    rw [e1, hgt, mov, (hs' x).2] at hx
    exact hx
  have h1 := key h hh rfl hp hz
  have h2 := key h' hh' he hp' (by rw [hz']; exact hz)
  rw [hz', hA] at h2
  set A := argMove G χ φ η.1.2 h (Matrix.of fun s => δ (h s) 0) t k
  set P := K.val θ (χ.map h) t k
  set P' := K.val θ (χ.map h') t k
  set z := (χ.map h * G.col φ) t k
  set C := coreMove K χ θ η.1.1 h (Matrix.of fun s => δ (h s) 0) t k
  set C' := coreMove K χ θ η.1.1 h' (Matrix.of fun s => δ (h' s) 0) t k
  -- the polynomials in `x` agree
  have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), (C / P + A * a.lin z) * x - A * a.quad z / P * x ^ 2
      = (C' / P' + A * a.lin z) * x - A * a.quad z / P' * x ^ 2 := by
    filter_upwards [h1, h2] with x h1 h2
    have h3 := add_right_cancel (add_left_cancel (h1.trans h2.symm))
    exact mul_right_cancel₀ (oneD_ne_zero hm k x) (smul_left_injective ℝ hΩ h3)
  have h4 : ∀ᶠ x in 𝓝 (0 : ℝ), (C / P + A * a.lin z) * -x - A * a.quad z / P * (-x) ^ 2
      = (C' / P' + A * a.lin z) * -x - A * a.quad z / P' * (-x) ^ 2 := by
    have h5 : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      have h6 := (continuous_neg (G := ℝ)).tendsto 0
      rwa [neg_zero] at h6
    exact h5.eventually h3
  obtain ⟨x, ⟨h5, h6⟩, hx⟩ := (((h3.and h4).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have hx0 : x ≠ 0 := hx
  have h7 : A * a.quad z / P = A * a.quad z / P' := by
    have h8 : (A * a.quad z / P - A * a.quad z / P') * x ^ 2 = 0 := by
      linear_combination (-1 / 2) * h5 + (-1 / 2) * h6
    exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right (pow_ne_zero 2 hx0))
  have hA0 : A = 0 := by
    by_contra hA0
    have h8 : A * a.quad z ≠ 0 := mul_ne_zero hA0 (a.quad_ne_zero hz)
    have h9 : P = P' := by
      rw [div_eq_div_iff hp hp'] at h7
      exact (mul_left_cancel₀ h8 h7).symm
    rw [h9] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hA0, C / P, ?_⟩
  filter_upwards [h1] with x hx
  rw [← hx, hA0, zero_mul, add_zero, zero_mul, zero_div, zero_mul, sub_zero]
  congr 1
  exact add_comm _ _

/-- **The derivatives of the motion of a word along `ω_k`:** the first is `ω̇_k` plus a multiple of
`ω_k`, and the second vanishes. -/
private theorem derivs_of_eq (hm : RowMap m) (hf : SingleRow (m 1)) {δ₀ : (d → ℝ) → d → ℝ}
    {e : d → ℝ} (hδ : AnalyticAt ℝ δ₀ e) {k : J} {ω ω' : d → ℝ} {ϑ : ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), δ₀ (e + one (m 1) k x • ω)
      = δ₀ e + (one (m 1) k x • ω' + (ϑ * x * oneD (m 1) k x) • ω)) :
    (∃ ϑ' : ℝ, fderiv ℝ δ₀ e ω = ω' + ϑ' • ω)
      ∧ fderiv ℝ (fun e' => fderiv ℝ δ₀ e' ω) e ω = 0 := by
  constructor
  · set S : Submodule ℝ (d → ℝ) := Submodule.span ℝ {ω}
    -- the function `δ₀(e + M(x) ω) - M(x) ω'` moves only along `ω`
    have h1 : HasDerivAt (fun x => δ₀ (e + one (m 1) k x • ω) - one (m 1) k x • ω')
        (oneD (m 1) k 0 • (fderiv ℝ δ₀ e ω - ω')) 0 := by
      have h2 := hasDerivAt_one hm k 0
      have h3 : HasFDerivAt δ₀ (fderiv ℝ δ₀ e) (e + one (m 1) k 0 • ω) := by
        rw [one_zero hf, zero_smul, add_zero]
        exact hδ.differentiableAt.hasFDerivAt
      have h4 := (h3.comp_hasDerivAt (0 : ℝ) ((h2.smul_const ω).const_add e)).sub
        (h2.smul_const ω')
      rw [map_smul, ← smul_sub] at h4
      exact h4
    have h2 := hasDerivAt_iff_tendsto_slope.1 h1
    have h3 : oneD (m 1) k 0 • (fderiv ℝ δ₀ e ω - ω') ∈ S := by
      refine S.isClosed_of_finiteDimensional.mem_of_tendsto h2
        ((h.filter_mono nhdsWithin_le_nhds).mono fun x hx => ?_)
      rw [slope_def_module, hx, one_zero hf, zero_smul, add_zero, zero_smul, sub_zero, sub_zero,
        show ∀ A B C : d → ℝ, A + (B + C) - B - A = C from fun A B C => by abel]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.mem_span_singleton_self _))
    obtain ⟨ϑ', hϑ'⟩ := Submodule.mem_span_singleton.1
      ((S.smul_mem_iff (oneD_ne_zero hm k 0)).1 h3)
    exact ⟨ϑ', by rw [hϑ', add_sub_cancel]⟩
  · refine fderiv_fderiv_eq_zero_of_odd hδ ω (tendsto_one hm hf k) (one_ne_zero' hm k) ?_
    have h5 : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      have h6 := (continuous_neg (G := ℝ)).tendsto 0
      rwa [neg_zero] at h6
    filter_upwards [h, h5.eventually h] with x h1 h2
    rw [one_neg hf, oneD_neg hm hf, neg_smul, ← sub_eq_add_neg] at h2
    rw [h1, h2, two_smul, show ϑ * -x * oneD (m 1) k x = -(ϑ * x * oneD (m 1) k x) by ring,
      neg_smul, neg_smul]
    abel

end OneGate

/-! ### Helpers: the choice of the word -/

section Choice

variable [DecidableEq T] {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ} {Q : Set (d → ℝ)}

/-- The state `h` with the row `x` at the token `t`. -/
private def putRow (h : Matrix T d ℝ) (t : T) (x : d → ℝ) : Matrix T d ℝ :=
  Matrix.of fun s => if s = t then x else h s

omit [Fintype T] [Fintype d] in
/-- The new row. -/
private theorem putRow_same (h : Matrix T d ℝ) (t : T) (x : d → ℝ) : putRow h t x t = x :=
  ite_eq_left rfl

omit [Fintype T] [Fintype d] in
/-- Putting the row of the state itself changes nothing. -/
private theorem putRow_self (h : Matrix T d ℝ) (t : T) : putRow h t (h t) = h := by
  funext s
  show (if s = t then h t else h s) = h s
  by_cases hs : s = t
  · rw [ite_eq_left hs, hs]
  · rw [ite_eq_right hs]

omit [Fintype T] [Fintype d] in
/-- All rows of the new state lie in `Q` if those of the old state and the new row do. -/
private theorem putRow_mem {h : Matrix T d ℝ} (hh : ∀ s, h s ∈ Q) (t : T) {x : d → ℝ}
    (hx : x ∈ Q) (s : T) : putRow h t x s ∈ Q := by
  show (if s = t then x else h s) ∈ Q
  split_ifs
  · exact hx
  · exact hh s

omit [Fintype T] in
/-- A normalization acts on every row by itself. -/
private theorem map_putRow (χ : Normalization) (h : Matrix T d ℝ) (t : T) (x : d → ℝ) :
    χ.map (putRow h t x) = putRow (χ.map h) t (nrow χ x) := by
  rw [map_eq_onRows]
  funext s
  show nrow χ (if s = t then x else h s) = if s = t then nrow χ x else nrow χ (h s)
  split_ifs <;> rfl

/-- `putRow` is analytic in the state and in the row. -/
private theorem analyticAt_putRow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}
    {f : P → Matrix T d ℝ} {g : P → d → ℝ} (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀)
    (t : T) : AnalyticAt ℝ (fun x => putRow (f x) t (g x)) x₀ := by
  refine analyticAt_pi_iff.2 fun s => ?_
  by_cases hs : s = t
  · have e : (fun x => putRow (f x) t (g x) s) = g := funext fun x => ite_eq_left hs
    rw [e]
    exact hg
  · have e : (fun x => putRow (f x) t (g x) s) = fun x => f x s := funext fun x => ite_eq_right hs
    rw [e]
    exact analyticAt_pi_iff.1 hf s

omit [DecidableEq T] in
/-- The numbers of the core are analytic in the hidden state. -/
private theorem analyticAt_val_map (hχ : χ.Pos) (hK : K.Analytic) (t : T) (j : J)
    (h : Matrix T d ℝ) : AnalyticAt ℝ (fun h : Matrix T d ℝ => K.val θ (χ.map h) t j) h :=
  analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)) rfl) t j

/-- If a number of the core depends on more than the row of its token, it does so at inputs that are
normalized states. -/
private theorem exists_state_varies (hχ : χ.Pos) (hK : K.Analytic) {t : T} {k : J}
    {v v' : Matrix T d ℝ} (hv : v t = v' t) (hne : K.val θ v t k ≠ K.val θ v' t k) :
    ∃ h h' : Matrix T d ℝ,
      K.val θ (χ.map h) t k ≠ K.val θ (χ.map (putRow h' t (h t))) t k := by
  by_contra hall
  push Not at hall
  have h1 : ∀ v v' : Matrix T d ℝ, K.val θ v t k - K.val θ (putRow v' t (v t)) t k = 0 := by
    have hKv : ∀ v : Matrix T d ℝ, AnalyticAt ℝ (fun v => K.val θ v) v := fun v =>
      hK.val_right θ v (Set.mem_univ _)
    intro v v'
    refine eq_zero_of_comp_map hχ (f := fun v => K.val θ v t k - K.val θ (putRow v' t (v t)) t k)
      (fun v _ => ?_) (fun h => ?_) v
    · exact (analyticAt_entry (hKv v) t k).fun_sub (analyticAt_entry ((hKv _).comp_of_eq
        (analyticAt_putRow analyticAt_const (analyticAt_pi_iff.1 analyticAt_id t) t) rfl) t k)
    · refine eq_zero_of_comp_map hχ
        (f := fun v' => K.val θ (χ.map h) t k - K.val θ (putRow v' t (χ.map h t)) t k)
        (fun v' _ => ?_) (fun h' => ?_) v'
      · exact analyticAt_const.fun_sub (analyticAt_entry ((hKv _).comp_of_eq
          (analyticAt_putRow analyticAt_id analyticAt_const t) rfl) t k)
      · have h2 := hall h h'
        rw [map_putRow] at h2
        have e : nrow χ (h t) = χ.map h t := by rw [map_eq_onRows]; rfl
        rw [e] at h2
        exact sub_eq_zero.2 h2
  refine hne (sub_eq_zero.1 ?_)
  have h2 := h1 v v'
  rwa [hv, putRow_self] at h2

/-- **What the proof uses of a word `e` for the gate `k`** (step "The choice of the word"): there
are two states in `Q` with this word at a token `t` at which the numbers `p_tk` have different
absolute values, and a state in `Q` with this word at a token `s` at which a number of the core at
another token depends on this word along `ω_k`. -/
private def Near (K : Core T J) (χ : Normalization) (θ : K.Wt d) (Ω : Matrix J d ℝ)
    (Q : Set (d → ℝ)) (k : J) (e : d → ℝ) : Prop :=
  (∃ (t : T) (h h' : Matrix T d ℝ), (∀ s, h s ∈ Q) ∧ (∀ s, h' s ∈ Q) ∧ h t = e ∧ h' t = e ∧
    K.val θ (χ.map h') t k ≠ 0 ∧ |K.val θ (χ.map h') t k| < |K.val θ (χ.map h) t k|) ∧
  ∃ (t s : T) (j : J) (H : Matrix T d ℝ), s ≠ t ∧ (∀ i, H i ∈ Q) ∧ H s = e ∧
    fderiv ℝ (fun h => K.val θ (χ.map h) t j) H (rowAt s (Ω k)) ≠ 0

/-- **The choice of the word.** -/
private theorem exists_near (hχ : χ.Pos) (hK : K.Analytic) (hQ : IsOpen Q) {y : d → ℝ}
    (hy : y ∈ Q) {k : J}
    (hvar : ∃ (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t k ≠ K.val θ v' t k)
    (hsees : ∃ (t s : T) (j : J), s ≠ t ∧ ∃ h : Matrix T d ℝ,
      fderiv ℝ (fun h => K.val θ (χ.map h) t j) h (rowAt s (Ω k)) ≠ 0) :
    ∃ e₀ ∈ Q, ∀ᶠ e in 𝓝 e₀, Near K χ θ Ω Q k e := by
  obtain ⟨t, v, v', hv, hne⟩ := hvar
  obtain ⟨t', s, j, hst, H₀, hH₀⟩ := hsees
  obtain ⟨g, g', hg⟩ := exists_state_varies hχ hK hv hne
  let P : Matrix T d ℝ → ℝ := fun h => K.val θ (χ.map h) t k
  have hPa : ∀ h, AnalyticAt ℝ P h := analyticAt_val_map hχ hK t k
  let X := Matrix T d ℝ × Matrix T d ℝ × Matrix T d ℝ
  have a1 : ∀ x : X, AnalyticAt ℝ (fun x : X => x.1) x := fun x => analyticAt_fst
  have a2 : ∀ x : X, AnalyticAt ℝ (fun x : X => x.2.1) x := fun x =>
    analyticAt_fst.comp analyticAt_snd
  have a3 : ∀ x : X, AnalyticAt ℝ (fun x : X => x.2.2) x := fun x =>
    analyticAt_snd.comp analyticAt_snd
  have a4 : ∀ x : X, AnalyticAt ℝ (fun x : X => x.1 t) x := fun x => analyticAt_pi_iff.1 (a1 x) t
  have b1 : ∀ x : X, AnalyticAt ℝ (fun x : X => P x.1) x := fun x =>
    (hPa x.1).comp_of_eq (a1 x) rfl
  have b2 : ∀ x : X, AnalyticAt ℝ (fun x : X => P (putRow x.2.1 t (x.1 t))) x := fun x =>
    (hPa _).comp_of_eq (analyticAt_putRow (a2 x) (a4 x) t) rfl
  -- a state at which `p` is not zero
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, P g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg ((hall g).trans (hall _).symm)
  -- all conditions hold for generic triples of states
  have c1 : Generically fun x : X => P x.1 - P (putRow x.2.1 t (x.1 t)) ≠ 0 :=
    ⟨_, fun x _ => (b1 x).fun_sub (b2 x), ⟨(g, g', 0), sub_ne_zero.2 hg⟩, fun _ hx => hx⟩
  have c2 : Generically fun x : X => P x.1 + P (putRow x.2.1 t (x.1 t)) ≠ 0 :=
    ⟨_, fun x _ => (b1 x).fun_add (b2 x), ⟨(g₀, g₀, 0), by
      show P g₀ + P (putRow g₀ t (g₀ t)) ≠ 0
      rw [putRow_self, ← two_mul]
      exact mul_ne_zero two_ne_zero hg₀⟩, fun _ hx => hx⟩
  have c3 : Generically fun x : X => P x.1 ≠ 0 :=
    ⟨_, fun x _ => b1 x, ⟨(g₀, 0, 0), hg₀⟩, fun _ hx => hx⟩
  have c4 : Generically fun x : X => P (putRow x.2.1 t (x.1 t)) ≠ 0 :=
    ⟨_, fun x _ => b2 x, ⟨(g₀, g₀, 0), by
      show P (putRow g₀ t (g₀ t)) ≠ 0
      rwa [putRow_self]⟩, fun _ hx => hx⟩
  have c5 : Generically fun x : X => fderiv ℝ (fun h => K.val θ (χ.map h) t' j)
      (putRow x.2.2 s (x.1 t)) (rowAt s (Ω k)) ≠ 0 :=
    ⟨_, fun x _ => analyticAt_fderiv_apply (analyticAt_val_map hχ hK t' j _)
      (analyticAt_putRow (a3 x) (a4 x) s) analyticAt_const, ⟨(Matrix.of fun _ => H₀ s, 0, H₀), by
        show fderiv ℝ (fun h => K.val θ (χ.map h) t' j) (putRow H₀ s (H₀ s)) (rowAt s (Ω k)) ≠ 0
        rwa [putRow_self]⟩, fun _ hx => hx⟩
  obtain ⟨F, hFa, hF0, hFP⟩ := (c1.and (c2.and (c3.and (c4.and c5))))
  -- a triple with all rows in `Q`
  let 𝒪 : Set X := {x | (∀ i, x.1 i ∈ Q) ∧ (∀ i, x.2.1 i ∈ Q) ∧ ∀ i, x.2.2 i ∈ Q}
  have h𝒪 : IsOpen 𝒪 := by
    have h1 : IsOpen {h : Matrix T d ℝ | ∀ i, h i ∈ Q} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => hQ.preimage (continuous_apply i)
    exact (h1.preimage continuous_fst).inter
      ((h1.preimage (continuous_fst.comp continuous_snd)).inter
        (h1.preimage (continuous_snd.comp continuous_snd)))
  have hFc : Continuous F := continuousOn_univ.1 hFa.continuousOn
  obtain ⟨x, hx, hFx⟩ := exists_mem_open_of_generically (Q := fun x => F x ≠ 0)
    ⟨F, hFa, hF0, fun _ hx => hx⟩ h𝒪
      ⟨(Matrix.of fun _ => y, Matrix.of fun _ => y, Matrix.of fun _ => y),
        fun _ => hy, fun _ => hy, fun _ => hy⟩
  -- nearby words in the place of the row `t` of the first state
  let Ψ : (d → ℝ) → X := fun e => (putRow x.1 t e, x.2)
  have hΨ : ContinuousAt Ψ (x.1 t) :=
    ((analyticAt_putRow analyticAt_const analyticAt_id t).prod analyticAt_const).continuousAt
  have hΨx : Ψ (x.1 t) = x := Prod.ext (putRow_self _ _) rfl
  have h1 : ∀ᶠ e in 𝓝 (x.1 t), Ψ e ∈ 𝒪 ∩ {x | F x ≠ 0} := by
    refine hΨ.eventually_mem ?_
    rw [hΨx]
    exact (h𝒪.inter (isOpen_ne_fun hFc continuous_const)).mem_nhds ⟨hx, hFx⟩
  refine ⟨x.1 t, hx.1 t, h1.mono fun e he => ?_⟩
  obtain ⟨⟨o1, o2, o3⟩, he2⟩ := he
  obtain ⟨p1, p2, p3, p4, p5⟩ := hFP _ he2
  have hee : (Ψ e).1 t = e := putRow_same _ _ _
  rw [hee] at p1 p2 p4 p5
  have heQ : e ∈ Q := by
    have h2 := o1 t
    rwa [hee] at h2
  have q1 : ∀ i, putRow (Ψ e).2.1 t e i ∈ Q := putRow_mem o2 t heQ
  refine ⟨?_, t', s, j, putRow (Ψ e).2.2 s e, hst, putRow_mem o3 s heQ, putRow_same _ _ _, p5⟩
  have hne : |P (Ψ e).1| ≠ |P (putRow (Ψ e).2.1 t e)| := fun h2 => by
    rcases abs_eq_abs.1 h2 with h3 | h3
    · exact p1 (sub_eq_zero.2 h3)
    · exact p2 (by rw [h3, neg_add_cancel])
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact ⟨t, _, _, q1, o1, putRow_same _ _ _, hee, p3, h2⟩
  · exact ⟨t, _, _, o1, q1, hee, putRow_same _ _ _, p4, h2⟩

end Choice

/-! ### Helpers: the end of the proof -/

section Ending

variable [DecidableEq T] [DecidableEq J] {m : ℝ → (J → ℝ) → J → ℝ} {θ : K.Wt d} {φ : G.Wt d}
  {Ω : Matrix J d ℝ} {r : Rest T d} {η : (K.Wt d × G.Wt d) × Matrix J d ℝ} {u : r.U}
  {Q : Set (d → ℝ)} {ρ : ℝ} {δ : (d → ℝ) → (J → ℝ) → d → ℝ}

/-- **What the open gate `k` says about a word** `e` as in `Near`: a small number of this gate does
not change its motion, the argument of the gate does not move, and the derivatives of the motion
`δ(e, 0)` along `ω_k`. -/
private theorem Flat.word_facts (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hχ : χ.Pos)
    (hK : K.Analytic) (hm : RowMap m) (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q)
    (hz : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Q) → ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hδ : AnalyticOnNhd ℝ (fun e => δ e 0) Q) (hΩ : ∀ k, Ω k ≠ 0) {k : J} {e : d → ℝ}
    (he : Near K χ θ Ω Q k e) :
    (∀ᶠ σ in 𝓝 (0 : ℝ), δ e (Pi.single k σ) = δ e 0) ∧
      (∀ (h : Matrix T d ℝ) (t : T), h t = e →
        argMove G χ φ η.1.2 h (Matrix.of fun s => δ (h s) 0) t k = 0) ∧
      (∃ ϑ : ℝ, fderiv ℝ (fun e => δ e 0) e (Ω k) = η.2 k + ϑ • Ω k) ∧
      fderiv ℝ (fun e' => fderiv ℝ (fun e => δ e 0) e' (Ω k)) e (Ω k) = 0 := by
  obtain ⟨⟨t, h, h', hh, hh', hte, hte', hp', hlt⟩, t', s, j, H, hst, hH, hse, hD⟩ := he
  have heQ : e ∈ Q := by
    rw [← hte]
    exact hh t
  have h1 : ∀ᶠ σ in 𝓝 (0 : ℝ), ∃ τ : ℝ, δ e (Pi.single k σ) = δ e 0 + τ • Ω k := by
    have h2 := hF.mod_row hm hf hρ hQ hh hh' (hte'.trans hte.symm) (hz h hh t k).ne' hlt
      (by rw [hte]; exact (hδ e heQ).continuousAt)
    rwa [hte] at h2
  have h2 : ∀ᶠ σ in 𝓝 (0 : ℝ), δ e (Pi.single k σ) = δ e 0 := by
    have h3 := hF.word_still hχ hK hm hf hρ hQ hH hst (hΩ j) (hz H hH t' j).ne' hD
      (by rw [hse]; exact h1)
    rwa [hse] at h3
  obtain ⟨h3, ϑ, h4⟩ := hF.no_arg hχ hm hf hρ hQ hh hh' (hte'.trans hte.symm) (hΩ k)
    (hz h hh t k).ne' hp' hlt (by rw [hte]; exact h2)
  rw [hte] at h4
  refine ⟨h2, fun g t₁ hg => ?_, derivs_of_eq hm hf (hδ e heQ) h4⟩
  rw [← h3]
  have e1 : g t₁ = h t := hg.trans hte.symm
  exact congrFun (argMove_congr hχ φ η.1.2 e1 (congrArg (fun e => δ e 0) e1)) k

omit [Fintype T] [DecidableEq T] in
/-- **The motions of the numbers of the core** (step "All tokens"): if the words move by `c + e Z`,
the number `p_tk` moves by `ϑ_k` times itself. -/
private theorem Flat.core_eq (hF : Flat K G a m χ θ φ Ω η Q ρ δ) (hm : RowMap m)
    (hf : SingleRow (m 1)) (hρ : 0 < ρ) (hQ : IsOpen Q) {h : Matrix T d ℝ} (hh : ∀ t, h t ∈ Q)
    {t : T} {k : J} (hΩ : Ω k ≠ 0) (hz : (χ.map h * G.col φ) t k ≠ 0)
    (hstill : ∀ᶠ σ in 𝓝 (0 : ℝ), δ (h t) (Pi.single k σ) = δ (h t) 0)
    (hA : argMove G χ φ η.1.2 h (Matrix.of fun s => δ (h s) 0) t k = 0) {c : d → ℝ}
    {Z : Matrix d d ℝ} {ϑ : ℝ} (hδZ : ∀ e ∈ Q, δ e 0 = c + e ᵥ* Z)
    (hΩZ : Ω k ᵥ* Z = η.2 k + ϑ • Ω k) :
    coreMove K χ θ η.1.1 h (Matrix.of fun s => δ (h s) 0) t k = ϑ * K.val θ (χ.map h) t k ∧
      (K.val θ (χ.map h) t k ≠ 0 →
        ∀ᶠ x in 𝓝 (0 : ℝ), ϑ * x * oneD (m 1) k x = ϑ * one (m 1) k x) := by
  set C := coreMove K χ θ η.1.1 h (Matrix.of fun s => δ (h s) 0) t k with hC
  set P := K.val θ (χ.map h) t k with hP
  -- the equation as a function of the value `g` of the gate
  obtain ⟨S, hS, hS'⟩ := exists_small a hz (one_ne_zero (α := ℝ))
  have h1 : ∀ᶠ g in 𝓝 (0 : ℝ), g * C * oneD (m 1) k (g * P) = ϑ * one (m 1) k (g * P) := by
    filter_upwards [hS.eventually (hF.still_gate hm hf hρ hQ hh hstill),
      hS.eventually (small_gate (K := K) (G := G) (a := a) (χ := χ) (θ := θ) (φ := φ) (Ω := Ω)
        hm hf hρ hQ (hh t) k)] with g h1 h2
    have e1 : a.level ((χ.map h * G.col φ) t k) (S g) = g := by
      have h3 := (hS' g).1
      rwa [mul_one] at h3
    have e2 : num K G a χ θ φ h t k (S g) = g * P := by rw [num, e1]
    have e3 : mov K G a χ θ φ η.1 h (Matrix.of fun s => δ (h s) 0) t k (S g) = g * C := by
      rw [mov, hA, e1, zero_mul, mul_zero, zero_add]
    rw [e2] at h2
    rw [e2, e3, hδZ _ h2.2, hδZ _ (hh t), add_vecMul, smul_vecMul, hΩZ, ← add_assoc,
      add_assoc (c + h t ᵥ* Z), add_assoc c] at h1
    have h3 := add_left_cancel (add_left_cancel h1)
    rw [smul_add, add_comm (one (m 1) k (g * P) • η.2 k), smul_smul] at h3
    have h4 := smul_left_injective ℝ hΩ (add_right_cancel h3)
    exact h4.trans (mul_comm _ _)
  -- divide by `g → 0`
  have h2 : C = ϑ * P := by
    have h3 : HasDerivAt (fun g => ϑ * one (m 1) k (g * P)) (ϑ * (oneD (m 1) k 0 * P)) 0 := by
      have h4 : HasDerivAt (one (m 1) k) (oneD (m 1) k 0) ((0 : ℝ) * P) := by
        rw [zero_mul]
        exact hasDerivAt_one hm k 0
      have h5 : HasDerivAt (fun g : ℝ => g * P) P 0 := by
        have h6 := (hasDerivAt_id (0 : ℝ)).mul_const P
        rwa [one_mul] at h6
      exact (h4.comp (0 : ℝ) h5).const_mul ϑ
    have h4 : Tendsto (fun g => C * oneD (m 1) k (g * P)) (𝓝[≠] 0) (𝓝 (C * oneD (m 1) k 0)) := by
      have h5 : Continuous fun g => C * oneD (m 1) k (g * P) :=
        continuous_const.mul ((continuous_oneD hm k).comp (continuous_id.mul continuous_const))
      have h6 := h5.tendsto 0
      rw [zero_mul] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    have h5 := tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1 h3).congr' (by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with g h6 h7
      have h8 : g ≠ 0 := h7
      rw [slope_def_field, ← h6, zero_mul, one_zero hf, mul_zero, sub_zero, sub_zero]
      field_simp)) h4
    exact mul_right_cancel₀ (oneD_ne_zero hm k 0) (by linear_combination -h5)
  refine ⟨h2, fun hP0 => ?_⟩
  have h3 : Tendsto (fun x : ℝ => x / P) (𝓝 0) (𝓝 0) := by
    have h4 : Continuous fun x : ℝ => x / P := continuous_id.div_const P
    have h5 := h4.tendsto 0
    rwa [zero_div] at h5
  filter_upwards [h3.eventually h1] with x hx
  rw [div_mul_cancel₀ x hP0, h2] at hx
  rw [← hx]
  field_simp

omit [Fintype T] [DecidableEq T] in
/-- **The end:** if the arguments of the gates stand still, the numbers of the core move by
constants `ϑ_k` times themselves, and `ω_k Z = ω̇_k + ϑ_k ω_k`, then the state after the layer moves
by its product with `Z`. -/
private theorem skipMove_eq_mul (hf : SingleRow (m 1)) {Z : Matrix d d ℝ} {ϑ : J → ℝ}
    {h : Matrix T d ℝ} (hA : argMove G χ φ η.1.2 h (h * Z) = 0)
    (hC : ∀ t j, coreMove K χ θ η.1.1 h (h * Z) t j = ϑ j * K.val θ (χ.map h) t j)
    (hride : ∀ k, ∀ᶠ y in 𝓝 (0 : ℝ), fderiv ℝ (m 1) (Pi.single k y) (Pi.single k (ϑ k * y)) k
      = ϑ k * m 1 (Pi.single k y) k)
    (hΩZ : ∀ k, Ω k ᵥ* Z = η.2 k + ϑ k • Ω k) (ς : T × J → ℝ) :
    skipMove K G a m χ θ φ Ω (1, h, ς) (h * Z, η) = skipOut K G a m χ θ φ Ω (1, h, ς) * Z := by
  set F := gatedVal K G a θ φ (χ.map h) ς with hFdef
  -- the gated numbers move by `ϑ_j` times themselves
  have h1 : gatedMove K G a θ φ 1 (χ.map h) ς
      (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * Z), η.1)
        = Matrix.of fun t j => ϑ j * F t j := by
    funext t j
    have h2 : gatedMove K G a θ φ 1 (χ.map h) ς
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * Z), η.1) t j
        = a.slope 1 ((χ.map h * G.col φ) t j) (ς (t, j))
            * (argMove G χ φ η.1.2 h (h * Z) t j * K.val θ (χ.map h) t j)
          + 1 * (a.level ((χ.map h * G.col φ) t j) (ς (t, j))
            * coreMove K χ θ η.1.1 h (h * Z) t j) := rfl
    have h3 : F t j = a.level ((χ.map h * G.col φ) t j) (ς (t, j)) * K.val θ (χ.map h) t j := rfl
    rw [h2, hC, hA, Matrix.zero_apply, Matrix.of_apply, h3]
    ring
  -- so do their images under the map of the rows
  have h2 : rowsMove (m 1) F (Matrix.of fun t j => ϑ j * F t j)
      = onRows (m 1) F * Matrix.diagonal ϑ := by
    funext t j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hf.ride ϑ hride (F t)) j
  have h3 : Ω * Z = Matrix.diagonal ϑ * Ω + η.2 := by
    funext j
    refine (hΩZ j).trans ?_
    funext l
    rw [Matrix.add_apply, Matrix.diagonal_mul, Pi.add_apply, add_comm]
    rfl
  show (1 : ℝ) • (h * Z) + (rowsMove (m 1) F (gatedMove K G a θ φ 1 (χ.map h) ς
      (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * Z), η.1)) * Ω
    + (1 : ℝ) • (onRows (m 1) F * η.2)) = (h + onRows (m 1) F * Ω) * Z
  rw [h1, h2, one_smul, one_smul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h3,
    Matrix.mul_add]

omit [DecidableEq T] in
/-- The equations at the words near `e₀` say all, as they are analytic in the hidden state. -/
private theorem eq_zero_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix T d ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ) {e₀ : d → ℝ} (t : T)
    {p : (d → ℝ) → Prop} (hQ : Q ∈ 𝓝 e₀) (hp : ∀ᶠ e in 𝓝 e₀, p e)
    (h : ∀ h : Matrix T d ℝ, (∀ s, h s ∈ Q) → p (h t) → f h = 0) (h' : Matrix T d ℝ) :
    f h' = 0 := by
  have h1 : ∀ s, Tendsto (fun h : Matrix T d ℝ => h s) (𝓝 (Matrix.of fun _ => e₀)) (𝓝 e₀) :=
    fun s => (continuous_apply s).tendsto (Matrix.of fun _ : T => e₀)
  have h2 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (Matrix.of fun _ => e₀), f h = 0 := by
    filter_upwards [eventually_all.2 fun s => (h1 s).eventually (eventually_mem_set.2 hQ),
      (h1 t).eventually hp] with g h3 h4
    exact h g h3 h4
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) h2 (Set.mem_univ h')

end Ending

end Helpers

variable [DecidableEq T] [DecidableEq J] {K : Core T J} {G : Gate J} {a : Act}
  {m : ℝ → (J → ℝ) → J → ℝ} {χ : Normalization} {θ : K.Wt d} {φ : G.Wt d} {Ω : Matrix J d ℝ}
  {r : Rest T d} {y : d → ℝ}

/-- **The word vectors move by a change of basis.** Let the later part of the network have an
injective derivative at all states with rows in a ball around `y`, on which the arguments of the
gates are positive. If a direction `(η, u)` of the weights after the table and motions `δ(e, ς)` of
the words are flat on all sequences of words with word vectors `e` in this ball and small numbers
`ς`, then `(η, u)` is flat at the true numbers of the gates for a motion `h Z` of every hidden state
`h`. -/
theorem WordWeights.exists_basisChange (hw : WordWeights K G χ θ φ Ω y) (hχ : χ.Pos)
    (hK : K.Analytic) (hm : RowMap m) (hm1 : SingleRow (m 1)) (hr : r.Analytic) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Metric.ball y ρ) → Function.Injective (fderiv ℝ r.B h))
    (hz : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Metric.ball y ρ) → ∀ t j, 0 < (χ.map h * G.col φ) t j)
    {η : (K.Wt d × G.Wt d) × Matrix J d ℝ} {u : r.U} {δ : (d → ℝ) → (J → ℝ) → d → ℝ}
    (hflat : ∀ (h : Matrix T d ℝ) (ς : T × J → ℝ), (∀ t, h t ∈ Metric.ball y ρ) →
      (∀ i, |ς i| < ρ) → skipMap K G a m χ θ φ Ω r (1, h, ς)
        (Matrix.of fun t => δ (h t) fun j => ς (t, j), η, u) = 0) :
    ∃ Z : Matrix d d ℝ, ∀ h : Matrix T d ℝ, skipMap K G a m χ θ φ Ω r
      (1, h, fun i => Real.sigmoid ((χ.map h * G.col φ) i.1 i.2)) (h * Z, η, u) = 0 := by
  obtain ⟨t₀, s₀, j₀, hst₀, hsees⟩ := hw.sees
  have : Nonempty T := ⟨t₀⟩
  have : Nonempty J := ⟨j₀⟩
  set Q := Metric.ball y ρ with hQdef
  have hQ : IsOpen Q := Metric.isOpen_ball
  have hyQ : y ∈ Q := Metric.mem_ball_self hρ
  have hΩ : ∀ k, Ω k ≠ 0 := fun k hk => by
    obtain ⟨h, hh⟩ := hsees k
    refine hh ?_
    have e : (rowAt s₀ (Ω k) : Matrix T d ℝ) = 0 := by
      funext s
      show (if s = s₀ then Ω k else 0) = 0
      rw [hk, ite_self]
    rw [e, map_zero]
  -- closed gates
  have hclosed : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Q) →
      fderiv ℝ r.B h (Matrix.of fun t => δ (h t) 0) + r.R h u = 0 := fun h hh =>
    closed_gates hm hm1 hρ hflat hh
  have hδ : AnalyticOnNhd ℝ (fun e => δ e 0) Q := analyticOnNhd_of_rest (T := T) hr hQ
    (fun e he => hinj _ fun _ => he) fun e he => hclosed (Matrix.of fun _ => e) fun _ => he
  -- one open gate, at words near `e₀ k`
  have hF : Flat K G a m χ θ φ Ω η Q ρ δ := flat_of_skipMap hm hm1 hρ hinj hflat
  choose e₀ he₀ hnear using fun k => exists_near (Ω := Ω) hχ hK hQ hyQ (hw.varies k)
    ⟨t₀, s₀, j₀, hst₀, hsees k⟩
  have hfacts := fun (k : J) (e : d → ℝ) (he : Near K χ θ Ω Q k e) =>
    hF.word_facts hχ hK hm hm1 hρ hQ hz hδ hΩ he
  -- the words move by `c + e Z`
  obtain ⟨c, Z, ϑ, hδZ, hΩZ⟩ := exists_affine (Ω := Ω) (Ω' := η.2) hw.apart hw.span hQ
    (convex_ball y ρ) ⟨y, hyQ⟩ hδ
      (fun k => ⟨e₀ k, he₀ k, (hnear k).mono fun e he => (hfacts k e he).2.2.1⟩)
      (fun k => ⟨e₀ k, he₀ k, (hnear k).mono fun e he => (hfacts k e he).2.2.2⟩)
  have hw₀ : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ Q) →
      (Matrix.of fun s => δ (h s) 0) = (Matrix.of fun _ => c) + h * Z := fun h hh =>
    funext fun t => hδZ (h t) (hh t)
  -- all tokens and all hidden states
  have hwa : ∀ h : Matrix T d ℝ,
      AnalyticAt ℝ (fun h : Matrix T d ℝ => (Matrix.of fun _ => c) + h * Z) h := fun h =>
    analyticAt_const.fun_add (analyticAt_matrix_mul analyticAt_id analyticAt_const)
  have hχa : ∀ h : Matrix T d ℝ, AnalyticAt ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h := fun h =>
    Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)
  have hDa : ∀ h : Matrix T d ℝ, AnalyticAt ℝ (fun h : Matrix T d ℝ =>
      fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h ((Matrix.of fun _ => c) + h * Z)) h :=
    fun h => analyticAt_fderiv_apply (hχa h) analyticAt_id (hwa h)
  have hA : ∀ h : Matrix T d ℝ, argMove G χ φ η.1.2 h ((Matrix.of fun _ => c) + h * Z) = 0 := by
    intro h
    funext t k
    refine eq_zero_of_near (f := fun h : Matrix T d ℝ =>
      argMove G χ φ η.1.2 h ((Matrix.of fun _ => c) + h * Z) t k) (fun h _ => ?_) t
        (hQ.mem_nhds (he₀ k)) (hnear k) (fun h hh he => ?_) h
    · exact analyticAt_entry ((analyticAt_matrix_mul (hDa h) analyticAt_const).fun_add
        (analyticAt_matrix_mul (hχa h) analyticAt_const)) t k
    · have h1 := (hfacts k _ he).2.1 h t rfl
      rwa [hw₀ h hh] at h1
  have hcore : ∀ (h : Matrix T d ℝ) (t : T) (k : J), (∀ s, h s ∈ Q) → Near K χ θ Ω Q k (h t) →
      coreMove K χ θ η.1.1 h ((Matrix.of fun _ => c) + h * Z) t k = ϑ k * K.val θ (χ.map h) t k ∧
        (K.val θ (χ.map h) t k ≠ 0 →
          ∀ᶠ x in 𝓝 (0 : ℝ), ϑ k * x * oneD (m 1) k x = ϑ k * one (m 1) k x) := by
    intro h t k hh he
    have h1 := hF.core_eq hm hm1 hρ hQ hh (hΩ k) (hz h hh t k).ne' (hfacts k _ he).1
      ((hfacts k _ he).2.1 h t rfl) hδZ (hΩZ k)
    rwa [hw₀ h hh] at h1
  have hC : ∀ (h : Matrix T d ℝ) (t : T) (j : J),
      coreMove K χ θ η.1.1 h ((Matrix.of fun _ => c) + h * Z) t j
        = ϑ j * K.val θ (χ.map h) t j := by
    intro h t k
    refine sub_eq_zero.1 (eq_zero_of_near (f := fun h : Matrix T d ℝ =>
      coreMove K χ θ η.1.1 h ((Matrix.of fun _ => c) + h * Z) t k - ϑ k * K.val θ (χ.map h) t k)
        (fun h _ => ?_) t (hQ.mem_nhds (he₀ k)) (hnear k)
          (fun h hh he => sub_eq_zero.2 (hcore h t k hh he).1) h)
    have h1 : AnalyticAt ℝ (fun h : Matrix T d ℝ => fderiv ℝ (K.val θ) (χ.map h)
        (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h ((Matrix.of fun _ => c) + h * Z))) h :=
      analyticAt_fderiv_apply (hK.val_right θ _ (Set.mem_univ _)) (hχa h) (hDa h)
    have h2 : AnalyticAt ℝ (fun h : Matrix T d ℝ => K.dot θ (χ.map h) η.1.1) h :=
      (hK.dot θ η.1.1 _ (Set.mem_univ _)).comp_of_eq (hχa h) rfl
    exact (analyticAt_entry (h1.fun_add h2) t k).fun_sub
      (analyticAt_const.fun_mul (analyticAt_val_map hχ hK t k h))
  have hride : ∀ k, ∀ᶠ x in 𝓝 (0 : ℝ), fderiv ℝ (m 1) (Pi.single k x) (Pi.single k (ϑ k * x)) k
      = ϑ k * m 1 (Pi.single k x) k := by
    intro k
    have he := (hnear k).self_of_nhds
    obtain ⟨t, h, h', hh, -, hte, -, -, hlt⟩ := he.1
    rw [← hte] at he
    filter_upwards [(hcore h t k hh he).2 (abs_pos.1 ((abs_nonneg _).trans_lt hlt))] with x hx
    rw [fderiv_single hm, Pi.single_eq_same]
    exact hx
  -- the constant `c`
  have hc : c = 0 := hw.centered c Z η.1.1 η.1.2 ϑ hA hC
  have hcZ : ∀ h : Matrix T d ℝ, (Matrix.of fun _ => c) + h * Z = h * Z := fun h => by
    have e : (Matrix.of fun _ => c : Matrix T d ℝ) = 0 := by
      rw [hc]
      rfl
    rw [e, zero_add]
  simp only [hcZ] at hA hC
  -- the later part of the network does not see the motion `h Z`
  have hall : ∀ h : Matrix T d ℝ, fderiv ℝ r.B h (h * Z) + r.R h u = 0 := by
    refine eq_zero_of_near (f := fun h => fderiv ℝ r.B h (h * Z) + r.R h u) (fun h _ => ?_) t₀
      (hQ.mem_nhds hyQ) (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
        fun h hh _ => ?_
    · exact (analyticAt_fderiv_apply (hr.output h (Set.mem_univ _)) analyticAt_id
        (analyticAt_matrix_mul analyticAt_id analyticAt_const)).fun_add
          (hr.motion u h (Set.mem_univ _))
    · have h1 := hclosed h hh
      rwa [hw₀ h hh, hcZ] at h1
  -- the true numbers of the gates
  refine ⟨Z, fun h => ?_⟩
  set ς : T × J → ℝ := fun i => Real.sigmoid ((χ.map h * G.col φ) i.1 i.2)
  show fderiv ℝ r.B (skipOut K G a m χ θ φ Ω (1, h, ς))
      (skipMove K G a m χ θ φ Ω (1, h, ς) (h * Z, η))
    + (1 : ℝ) • r.R (skipOut K G a m χ θ φ Ω (1, h, ς)) u = 0
  rw [one_smul, skipMove_eq_mul hm1 (hA h) (hC h) hride hΩZ]
  exact hall _

end LinearHybrid
