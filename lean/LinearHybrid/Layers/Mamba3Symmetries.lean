import LinearHybrid.General.Analytic
import LinearHybrid.Layers.Mamba3Rows

/-!
# The symmetries of the memory of Mamba-3

* `mamba3Core_analytic`: the memory of Mamba-3 is analytic.
* `mamba3Core_symmetric`, `mamba3Core_fixed`: its symmetries. The maps (iv) of Proposition 2
  multiply the keys by numbers `a`, which are equal at the two channels of a pair, the queries by `c
  / a`, the values by `1 / c`, and `δ` by `c`. Without output normalization there are also the
  rescalings (ii) of the columns of `W_V`.
-/

namespace LinearHybrid

open Matrix HyperLatent Mamba3Head SoftmaxHead
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H]
  [DecidableEq R] [DecidableEq U] [DecidableEq V] {εq εk : ℝ}

/-! ### The parts of a head -/

/-- The transition `A_t = α_t 𝓡_t` of a head. -/
noncomputable def transition (Z : Matrix (Fin n) (Mamba3Col H R U V) ℝ) (e : Mamba3Params H R U)
    (h : H) (t : Fin n) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  forget (Z t) e h • rot (stepSize (Z t) e h • fun m => Z t (.angle m))

/-- What token `t` writes in a head. -/
noncomputable def written (εk : ℝ) (Z : Matrix (Fin n) (Mamba3Col H R U V) ℝ)
    (e : Mamba3Params H R U) (h : H) (t : Fin n) : Matrix (RotChan R U) V ℝ :=
  ((1 - mixing (Z t) h) * stepSize (Z t) e h) • (transition Z e h t
      * previousWrite (fun s => keys εk (Z s) e h) (fun s j => Z s (.v h j)) t)
    + (mixing (Z t) h * stepSize (Z t) e h) • vecMulVec (keys εk (Z t) e h) fun j => Z t (.v h j)

/-- The numbers of the core. -/
theorem mamba3Core_p (Z : Matrix (Fin n) (Mamba3Col H R U V) ℝ) (e : Mamba3Params H R U)
    (t : Fin n) (h : H) (j : V) : (mamba3Core n H R U V εq εk).p Z e t (h, j)
      = (queries εq (Z t) e h ᵥ* memory (transition Z e h) (written εk Z e h) (t + 1)) j
        + e.2.2.2.2.2 h * Z t (.v h j) := rfl

/-! ### The memory is analytic -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

/-- A memory is analytic if its transitions and what the tokens write are. -/
private theorem analyticAt_memory {K V : Type*} [Fintype K] {A : P → Fin n → Matrix K K ℝ}
    {B : P → Fin n → Matrix K V ℝ} (hA : ∀ t i j, AnalyticAt ℝ (fun x => A x t i j) x₀)
    (hB : ∀ t i j, AnalyticAt ℝ (fun x => B x t i j) x₀) (m : ℕ) (i : K) (j : V) :
    AnalyticAt ℝ (fun x => memory (A x) (B x) m i j) x₀ := by
  induction m generalizing i j with
  | zero => exact analyticAt_const
  | succ m ih =>
    by_cases hm : m < n
    · have h1 : ∀ x, memory (A x) (B x) (m + 1) i j
          = (A x ⟨m, hm⟩ * memory (A x) (B x) m) i j + B x ⟨m, hm⟩ i j := fun x =>
        congrFun (congrFun (memory_succ (A x) (B x) ⟨m, hm⟩) i) j
      simp only [h1]
      exact (analyticAt_mul_apply (hA _ i) fun l => ih l j).fun_add (hB _ i j)
    · have h1 : ∀ x, memory (A x) (B x) (m + 1) = memory (A x) (B x) m := fun x => dite_eq_right hm
      simp only [h1]
      exact ih i j

/-- What the token before contributes is analytic. -/
private theorem analyticAt_previousWrite {K V : Type*} {k : P → Fin n → K → ℝ}
    {u : P → Fin n → V → ℝ} (hk : ∀ s l, AnalyticAt ℝ (fun x => k x s l) x₀)
    (hu : ∀ s j, AnalyticAt ℝ (fun x => u x s j) x₀) (t : Fin n) (l : K) (j : V) :
    AnalyticAt ℝ (fun x => previousWrite (k x) (u x) t l j) x₀ := by
  by_cases h : (t : ℕ) = 0
  · have h1 : ∀ x, previousWrite (k x) (u x) t = 0 := fun x => ite_eq_left h
    simp only [h1]
    exact analyticAt_const
  · have h1 : ∀ x, previousWrite (k x) (u x) t l j
        = k x ⟨t - 1, (Nat.sub_le _ _).trans_lt t.2⟩ l
          * u x ⟨t - 1, (Nat.sub_le _ _).trans_lt t.2⟩ j := fun x => by
      rw [previousWrite, ite_eq_right h, vecMulVec_apply]
    simp only [h1]
    exact (hk _ l).fun_mul (hu _ j)

end Analytic

/-- The memory is analytic in the products `v W` and in the other parameters. -/
theorem mamba3Core_analytic (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Analytic := by
  refine fun x _ => analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun hj => ?_
  -- the entries of the products and of the other parameters
  have hZ : ∀ s c, AnalyticAt ℝ
      (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U => x.1 s c) x :=
    fun s c => analyticAt_entry analyticAt_fst s c
  have e1 : AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      x.2) x := analyticAt_snd
  have e2 := analyticAt_snd.comp e1
  have e3 := analyticAt_snd.comp e2
  have e4 := analyticAt_snd.comp e3
  have e5 := analyticAt_snd.comp e4
  have hγQ : ∀ l, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      x.2.1 l) x := fun l => analyticAt_pi_iff.1 (analyticAt_fst.comp e1) l
  have hγK : ∀ l, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      x.2.2.1 l) x := fun l => analyticAt_pi_iff.1 (analyticAt_fst.comp e2) l
  have hbQ : ∀ h l, AnalyticAt ℝ
      (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U => x.2.2.2.1 h l) x :=
    fun h l => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_fst.comp e3) h) l
  have hbK : ∀ h l, AnalyticAt ℝ
      (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U => x.2.2.2.2.1 h l) x :=
    fun h l => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_fst.comp e4) h) l
  have hb : ∀ h, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      x.2.2.2.2.2.1 h) x := fun h => analyticAt_pi_iff.1 (analyticAt_fst.comp e5) h
  have hδ : ∀ h, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      x.2.2.2.2.2.2 h) x := fun h => analyticAt_pi_iff.1 (analyticAt_snd.comp e5) h
  obtain ⟨h, j⟩ := hj
  -- the numbers of a head
  have hQ : ∀ s l, AnalyticAt ℝ
      (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
        queries εq (x.1 s) x.2 h l) x := fun s l =>
    ((hγQ l).fun_mul (analyticAt_rmsRow hq (fun l => hZ s (.q l)) l)).fun_add (hbQ h l)
  have hKe : ∀ s l, AnalyticAt ℝ
      (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
        keys εk (x.1 s) x.2 h l) x := fun s l =>
    ((hγK l).fun_mul (analyticAt_rmsRow hk (fun l => hZ s (.k l)) l)).fun_add (hbK h l)
  have hΔ : ∀ s, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      stepSize (x.1 s) x.2 h) x := fun s => analyticAt_softplus ((hZ s (.step h)).fun_add (hb h))
  have hη : ∀ s, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      mixing (x.1 s) h) x := fun s => analyticAt_sigmoid' (hZ s (.mix h))
  have hα : ∀ s, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ × Mamba3Params H R U =>
      forget (x.1 s) x.2 h) x := fun s =>
    ((analyticAt_softplus (hZ s (.decay h))).fun_mul (hΔ s)).fun_neg.rexp
  have hA : ∀ s i l, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ
      × Mamba3Params H R U => transition x.1 x.2 h s i l) x := fun s i l =>
    (hα s).fun_mul (analyticAt_rot (fun m => (hΔ s).fun_mul (hZ s (.angle m))) i l)
  have hB : ∀ s i l, AnalyticAt ℝ (fun x : Matrix (Fin n) (Mamba3Col H R U V) ℝ
      × Mamba3Params H R U => written εk x.1 x.2 h s i l) x := fun s i l =>
    (((analyticAt_const.fun_sub (hη s)).fun_mul (hΔ s)).fun_mul (analyticAt_mul_apply (hA s i)
      fun m => analyticAt_previousWrite hKe (fun s j => hZ s (.v h j)) s m l)).fun_add
        (((hη s).fun_mul (hΔ s)).fun_mul ((hKe s i).fun_mul (hZ s (.v h l))))
  exact (Finset.analyticAt_fun_sum _ fun l _ => (hQ t l).fun_mul
    (analyticAt_memory hA hB (t + 1) l j)).fun_add ((hδ h).fun_mul (hZ t (.v h j)))

/-! ### Rescalings of keys, queries and values -/

section Scaled

/-- If the transitions commute with a matrix `D`, a memory follows a change of what the tokens write
by `D` on the left and by any matrix on the right. -/
private theorem memory_scaled {K V : Type*} [Fintype K] [Fintype V] {A : Fin n → Matrix K K ℝ}
    {B B' : Fin n → Matrix K V ℝ} {D : Matrix K K ℝ} {E : Matrix V V ℝ}
    (hA : ∀ t, A t * D = D * A t) (hB : ∀ t, B' t = D * B t * E) (m : ℕ) :
    memory A B' m = D * memory A B m * E := by
  induction m with
  | zero => rw [memory_zero, memory_zero, Matrix.mul_zero, Matrix.zero_mul]
  | succ m ih =>
    by_cases hm : m < n
    · rw [show m + 1 = ((⟨m, hm⟩ : Fin n) : ℕ) + 1 from rfl, memory_succ, memory_succ]
      show A ⟨m, hm⟩ * memory A B' m + B' ⟨m, hm⟩ = D * (A ⟨m, hm⟩ * memory A B m + B ⟨m, hm⟩) * E
      rw [ih, hB, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA,
        ← Matrix.mul_assoc]
    · rw [memory, memory, dite_eq_right hm, dite_eq_right hm]
      exact ih

/-- The columns of `W_V`, or the products with them, multiplied by numbers `b`. -/
def scaleV {ι : Type*} (b : H → V → ℝ) (M : Matrix ι (Mamba3Col H R U V) ℝ) :
    Matrix ι (Mamba3Col H R U V) ℝ := Matrix.of fun i => fun
  | .q l => M i (.q l)
  | .k l => M i (.k l)
  | .v h j => b h j * M i (.v h j)
  | .step h => M i (.step h)
  | .decay h => M i (.decay h)
  | .mix h => M i (.mix h)
  | .angle m => M i (.angle m)

/-- The gains and biases of the keys multiplied by `a`, those of the queries by `c / a`, and `δ`
multiplied by `c`. -/
noncomputable def scaleE (a : RotChan R U → ℝ) (c : ℝ) (e : Mamba3Params H R U) :
    Mamba3Params H R U :=
  (fun l => c * (a l)⁻¹ * e.1 l, fun l => a l * e.2.1 l, fun h l => c * (a l)⁻¹ * e.2.2.1 h l,
    fun h l => a l * e.2.2.2.1 h l, e.2.2.2.2.1, fun h => c * e.2.2.2.2.2 h)

variable {Z : Matrix (Fin n) (Mamba3Col H R U V) ℝ} {e : Mamba3Params H R U} {a : RotChan R U → ℝ}
  {b : H → V → ℝ} {c : ℝ}

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
private theorem scaled_queries (t : Fin n) (h : H) : queries εq (scaleV b Z t) (scaleE a c e) h
    = fun l => c * (a l)⁻¹ * queries εq (Z t) e h l := funext fun l => by
  show c * (a l)⁻¹ * e.1 l * _ + c * (a l)⁻¹ * e.2.2.1 h l = c * (a l)⁻¹ * (e.1 l * _ + e.2.2.1 h l)
  rw [mul_add, mul_assoc (c * (a l)⁻¹)]
  rfl

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
private theorem scaled_keys (t : Fin n) (h : H) : keys εk (scaleV b Z t) (scaleE a c e) h
    = fun l => a l * keys εk (Z t) e h l := funext fun l => by
  show a l * e.2.1 l * _ + a l * e.2.2.2.1 h l = a l * (e.2.1 l * _ + e.2.2.2.1 h l)
  rw [mul_add, mul_assoc (a l)]
  rfl

/-- A rotation commutes with a diagonal matrix whose entries at the two channels of a pair are
equal. -/
private theorem rot_mul_diagonal (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) (φ : R → ℝ) :
    rot φ * diagonal a = diagonal a * rot φ := by
  ext l l'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : a l = a l'
  · rw [h, mul_comm]
  · rw [rot_apply_eq_zero ha φ h, zero_mul, mul_zero]

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] in
private theorem transition_mul_diagonal (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) (h : H)
    (t : Fin n) : transition Z e h t * diagonal a = diagonal a * transition Z e h t := by
  rw [transition, Matrix.smul_mul, rot_mul_diagonal ha, Matrix.mul_smul]

omit [Fintype H] [DecidableEq H] in
private theorem scaled_written (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) (h : H) (t : Fin n) :
    written εk (scaleV b Z) (scaleE a c e) h t
      = diagonal a * written εk Z e h t * diagonal (b h) := by
  -- a product of a key and a value
  have h1 : ∀ s s' : Fin n, vecMulVec (keys εk (scaleV b Z s) (scaleE a c e) h)
      (fun j => scaleV b Z s' (.v h j))
      = diagonal a * vecMulVec (keys εk (Z s) e h) (fun j => Z s' (.v h j)) * diagonal (b h) := by
    intro s s'
    ext l j
    rw [scaled_keys, Matrix.mul_diagonal, Matrix.diagonal_mul, vecMulVec_apply, vecMulVec_apply]
    show a l * keys εk (Z s) e h l * (b h j * Z s' (.v h j)) = _
    ring
  have h2 : previousWrite (fun s => keys εk (scaleV b Z s) (scaleE a c e) h)
      (fun s j => scaleV b Z s (.v h j)) t
      = diagonal a * previousWrite (fun s => keys εk (Z s) e h) (fun s j => Z s (.v h j)) t
        * diagonal (b h) := by
    unfold previousWrite
    split_ifs
    · rw [Matrix.mul_zero, Matrix.zero_mul]
    · exact h1 _ _
  have e1 : mixing (scaleV b Z t) h = mixing (Z t) h := rfl
  have e2 : stepSize (scaleV b Z t) (scaleE a c e) h = stepSize (Z t) e h := rfl
  have e3 : transition (scaleV b Z) (scaleE a c e) h t = transition Z e h t := rfl
  rw [written, written, e1, e2, e3, h1, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    transition_mul_diagonal ha, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (diagonal a) (transition Z e h t)]

/-- **The outputs after the rescalings:** they are multiplied by `c b`. -/
theorem mamba3Core_p_scaled (ha0 : ∀ l, a l ≠ 0) (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1)))
    (t : Fin n) (h : H) (j : V) :
    (mamba3Core n H R U V εq εk).p (scaleV b Z) (scaleE a c e) t (h, j)
      = c * b h j * (mamba3Core n H R U V εq εk).p Z e t (h, j) := by
  rw [mamba3Core_p, mamba3Core_p, scaled_queries]
  have h1 : memory (transition (scaleV b Z) (scaleE a c e) h)
      (written εk (scaleV b Z) (scaleE a c e) h) (t + 1)
      = diagonal a * memory (transition Z e h) (written εk Z e h) (t + 1) * diagonal (b h) :=
    memory_scaled (transition_mul_diagonal ha h) (scaled_written ha h) _
  rw [h1]
  show (_ ᵥ* _) j + c * e.2.2.2.2.2 h * (b h j * Z t (.v h j)) = _
  have h2 : ∀ S : Matrix (RotChan R U) V ℝ, ((fun l => c * (a l)⁻¹ * queries εq (Z t) e h l)
      ᵥ* (diagonal a * S * diagonal (b h))) j = c * b h j * (queries εq (Z t) e h ᵥ* S) j := by
    intro S
    simp only [vecMul, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := ha0 l
    field_simp
  rw [h2]
  ring

end Scaled

/-! ### The symmetries -/

section Directions

variable {d : Type} [Fintype d]

/-- One number for every pair and every other channel, as numbers for the channels. -/
def onChannels (μ : R ⊕ U → ℝ) : RotChan R U → ℝ :=
  Sum.elim (fun x => μ (.inl x.1)) fun u => μ (.inr u)

omit [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U] in
private theorem onChannels_add (μ μ' : R ⊕ U → ℝ) (l : RotChan R U) :
    onChannels (μ + μ') l = onChannels μ l + onChannels μ' l := by cases l <;> rfl

omit [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U] in
private theorem onChannels_smul (c : ℝ) (μ : R ⊕ U → ℝ) (l : RotChan R U) :
    onChannels (c • μ) l = c * onChannels μ l := by cases l <;> rfl

/-- **The direction of the symmetries** at the weights `θ`, for the numbers `x = (ϑ, μ, τ)`: the
column `j` of `W_V` of head `h` moves by `ϑ_hj - τ` times itself, `γ^K` and `b^K` by `μ`, `γ^Q` and
`b^Q` by `τ - μ`, and `δ` by `τ`. -/
private noncomputable def symDir (θ : Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U) :
    ((H × V → ℝ) × (R ⊕ U → ℝ) × ℝ) →ₗ[ℝ] Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U where
  toFun x := (Matrix.of fun i => fun
      | .v h j => (x.1 (h, j) - x.2.2) * θ.1 i (.v h j)
      | _ => 0,
    fun l => (x.2.2 - onChannels x.2.1 l) * θ.2.1 l, fun l => onChannels x.2.1 l * θ.2.2.1 l,
    fun h l => (x.2.2 - onChannels x.2.1 l) * θ.2.2.2.1 h l,
    fun h l => onChannels x.2.1 l * θ.2.2.2.2.1 h l, 0, fun h => x.2.2 * θ.2.2.2.2.2.2 h)
  map_add' x y := by
    refine Prod.ext (Matrix.ext fun i c => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext
      (funext fun l => ?_) (Prod.ext (funext fun h => funext fun l => ?_) (Prod.ext
        (funext fun h => funext fun l => ?_) (Prod.ext (add_zero _).symm (funext fun h => ?_))))))
    · cases c
      case v h j =>
        show (x.1 (h, j) + y.1 (h, j) - (x.2.2 + y.2.2)) * θ.1 i (.v h j)
          = (x.1 (h, j) - x.2.2) * θ.1 i (.v h j) + (y.1 (h, j) - y.2.2) * θ.1 i (.v h j)
        ring
      all_goals exact (add_zero _).symm
    · show (x.2.2 + y.2.2 - onChannels (x.2.1 + y.2.1) l) * _ = _ * _ + _ * _
      rw [onChannels_add]
      ring
    · show onChannels (x.2.1 + y.2.1) l * _ = _ * _ + _ * _
      rw [onChannels_add]
      ring
    · show (x.2.2 + y.2.2 - onChannels (x.2.1 + y.2.1) l) * _ = _ * _ + _ * _
      rw [onChannels_add]
      ring
    · show onChannels (x.2.1 + y.2.1) l * _ = _ * _ + _ * _
      rw [onChannels_add]
      ring
    · exact add_mul _ _ _
  map_smul' c x := by
    refine Prod.ext (Matrix.ext fun i a => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext
      (funext fun l => ?_) (Prod.ext (funext fun h => funext fun l => ?_) (Prod.ext
        (funext fun h => funext fun l => ?_) (Prod.ext (smul_zero _).symm (funext fun h => ?_))))))
    · cases a
      case v h j =>
        show (c * x.1 (h, j) - c * x.2.2) * θ.1 i (.v h j)
          = c * ((x.1 (h, j) - x.2.2) * θ.1 i (.v h j))
        ring
      all_goals exact (mul_zero _).symm
    · show (c * x.2.2 - onChannels (c • x.2.1) l) * _ = c * (_ * _)
      rw [onChannels_smul]
      ring
    · show onChannels (c • x.2.1) l * _ = c * (_ * _)
      rw [onChannels_smul]
      ring
    · show (c * x.2.2 - onChannels (c • x.2.1) l) * _ = c * (_ * _)
      rw [onChannels_smul]
      ring
    · show onChannels (c • x.2.1) l * _ = c * (_ * _)
      rw [onChannels_smul]
      ring
    · exact mul_assoc _ _ _

/-- The derivative of `e^{s r} w` at `s = 0`. -/
private theorem hasDerivAt_exp_mul (r w : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s * r) * w) (r * w) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const r).exp).mul_const w
  simpa using h1

/-- **The symmetries as a curve of weights** that starts at `θ`. -/
private noncomputable def symCurve (θ : Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U)
    (x : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ) (s : ℝ) :
    Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U :=
  (scaleV (fun h j => Real.exp (s * (x.1 (h, j) - x.2.2))) θ.1,
    scaleE (fun l => Real.exp (s * onChannels x.2.1 l)) (Real.exp (s * x.2.2)) θ.2)

omit [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
/-- The curve moves in the direction `symDir`. -/
private theorem hasDerivAt_symCurve (θ : Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U)
    (x : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ) : HasDerivAt (symCurve θ x) (symDir θ x) 0 := by
  -- `c / a` as an exponential
  have h1 : ∀ (l : RotChan R U) (w : ℝ), HasDerivAt (fun s : ℝ =>
      Real.exp (s * x.2.2) * (Real.exp (s * onChannels x.2.1 l))⁻¹ * w)
      ((x.2.2 - onChannels x.2.1 l) * w) 0 := by
    intro l w
    have h2 : ∀ s : ℝ, Real.exp (s * x.2.2) * (Real.exp (s * onChannels x.2.1 l))⁻¹
        = Real.exp (s * (x.2.2 - onChannels x.2.1 l)) := fun s => by
      rw [mul_sub, Real.exp_sub, div_eq_mul_inv]
    simp only [h2]
    exact hasDerivAt_exp_mul _ _
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_
    (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)))))
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun c => ?_
    cases c
    case v h j => exact hasDerivAt_exp_mul _ _
    all_goals exact hasDerivAt_const _ _
  · exact hasDerivAt_pi.2 fun l => h1 l _
  · exact hasDerivAt_pi.2 fun l => hasDerivAt_exp_mul _ _
  · exact hasDerivAt_pi.2 fun h => hasDerivAt_pi.2 fun l => h1 l _
  · exact hasDerivAt_pi.2 fun h => hasDerivAt_pi.2 fun l => hasDerivAt_exp_mul _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_pi.2 fun h => hasDerivAt_exp_mul _ _

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] [Fintype d] in
/-- The curve starts at `θ`. -/
private theorem symCurve_zero (θ : Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U)
    (x : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ) : symCurve θ x 0 = θ := by
  have h1 : ∀ r : ℝ, Real.exp (0 * r) = 1 := fun r => by rw [zero_mul, Real.exp_zero]
  refine Prod.ext (Matrix.ext fun i c => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext
    (funext fun l => ?_) (Prod.ext (funext fun h => funext fun l => ?_) (Prod.ext
      (funext fun h => funext fun l => ?_) (Prod.ext rfl (funext fun h => ?_))))))
  · cases c
    case v h j =>
      show Real.exp (0 * _) * _ = _
      rw [h1, one_mul]
    all_goals rfl
  · show Real.exp (0 * _) * (Real.exp (0 * _))⁻¹ * _ = _
    rw [h1, h1, inv_one, mul_one, one_mul]
  · show Real.exp (0 * _) * _ = _
    rw [h1, one_mul]
  · show Real.exp (0 * _) * (Real.exp (0 * _))⁻¹ * _ = _
    rw [h1, h1, inv_one, mul_one, one_mul]
  · show Real.exp (0 * _) * _ = _
    rw [h1, one_mul]
  · show Real.exp (0 * _) * _ = _
    rw [h1, one_mul]

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] in
/-- The products with rescaled columns. -/
theorem mul_scaleV (v : Matrix (Fin n) d ℝ) (b : H → V → ℝ)
    (W : Matrix d (Mamba3Col H R U V) ℝ) : v * scaleV b W = scaleV b (v * W) := by
  ext t c
  cases c
  case v h j =>
    show ∑ i, v t i * (b h j * W i (.v h j)) = b h j * ∑ i, v t i * W i (.v h j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  all_goals rfl

/-- **Along this direction every output moves by `ϑ` times itself.** -/
private theorem dot_symDir (hq : 0 < εq) (hk : 0 < εk) (θ : (mamba3Core n H R U V εq εk).Wt d)
    (x : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ) (v : Matrix (Fin n) d ℝ) (t : Fin n) (hj : H × V) :
    (mamba3Core n H R U V εq εk).dot θ v (symDir θ x) t hj
      = x.1 hj * (mamba3Core n H R U V εq εk).val θ v t hj := by
  have hK := mamba3Core_analytic (n := n) (H := H) (R := R) (U := U) (V := V) hq hk
  -- the derivative along the curve, by the chain rule
  have h1 : HasDerivAt (fun s => (mamba3Core n H R U V εq εk).val (symCurve θ x s) v t hj)
      ((mamba3Core n H R U V εq εk).dot θ v (symDir θ x) t hj) 0 := by
    have h2 : DifferentiableAt ℝ (fun θ' => (mamba3Core n H R U V εq εk).val θ' v) θ :=
      ((hK.val (θ, v) (Set.mem_univ _)).comp_of_eq
        (f := fun θ' : (mamba3Core n H R U V εq εk).Wt d => (θ', v))
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    have h3 := h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_symCurve θ x)
      (symCurve_zero θ x).symm
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) hj
  -- the outputs along the curve
  have h2 : ∀ s, (mamba3Core n H R U V εq εk).val (symCurve θ x s) v t hj
      = Real.exp (s * x.1 hj) * (mamba3Core n H R U V εq εk).val θ v t hj := by
    intro s
    obtain ⟨h, j⟩ := hj
    have h3 := mamba3Core_p_scaled (n := n) (εq := εq) (εk := εk) (Z := v * θ.1) (e := θ.2)
      (a := fun l => Real.exp (s * onChannels x.2.1 l)) (c := Real.exp (s * x.2.2))
      (b := fun h j => Real.exp (s * (x.1 (h, j) - x.2.2))) (fun l => (Real.exp_pos _).ne')
      (fun m => rfl) t h j
    have h4 := congrArg (fun Z => (mamba3Core n H R U V εq εk).p Z
      (scaleE (fun l => Real.exp (s * onChannels x.2.1 l)) (Real.exp (s * x.2.2)) θ.2) t (h, j))
        (mul_scaleV v (fun h j => Real.exp (s * (x.1 (h, j) - x.2.2))) θ.1)
    refine h4.trans (h3.trans (congrArg (· * _) ?_))
    rw [← Real.exp_add]
    congr 1
    ring
  refine h1.unique ?_
  simp only [h2]
  exact hasDerivAt_exp_mul _ _

/-- At generic weights `γ^K` has no zero entry and `δ` is not zero. -/
private theorem generic_params [Nonempty H] :
    Generically fun θ : (mamba3Core n H R U V εq εk).Wt d =>
      (∀ l : RotChan R U, θ.2.2.1 l ≠ 0) ∧ ∃ h : H, θ.2.2.2.2.2.2 h ≠ 0 := by
  obtain ⟨h₀⟩ := ‹Nonempty H›
  refine Generically.and (Generically.all fun l => ?_) ?_
  · let f : (mamba3Core n H R U V εq εk).Wt d →ₗ[ℝ] ℝ :=
      { toFun := fun θ => θ.2.2.1 l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ⟨f, f.toContinuousLinearMap.analyticOnNhd _,
      ⟨(0, (0, fun _ => 1, 0, 0, 0, 0)), one_ne_zero⟩, fun _ h => h⟩
  · let f : (mamba3Core n H R U V εq εk).Wt d →ₗ[ℝ] ℝ :=
      { toFun := fun θ => θ.2.2.2.2.2.2 h₀, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
    exact ⟨f, f.toContinuousLinearMap.analyticOnNhd _,
      ⟨(0, (0, 0, 0, 0, 0, fun _ => 1)), one_ne_zero⟩, fun _ h => ⟨h₀, h⟩⟩

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] [Fintype d] in
/-- At such weights the numbers `μ` and `τ` are determined by the direction. -/
private theorem eq_zero_of_symDir {θ : Matrix d (Mamba3Col H R U V) ℝ × Mamba3Params H R U}
    (h1 : ∀ l : RotChan R U, θ.2.2.1 l ≠ 0) (h2 : ∃ h : H, θ.2.2.2.2.2.2 h ≠ 0)
    {x : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ} (hx : symDir θ x = 0) : x.2 = 0 := by
  obtain ⟨h, hh⟩ := h2
  have h3 : ∀ l : RotChan R U, onChannels x.2.1 l = 0 := fun l =>
    (mul_eq_zero.1 (congrFun (congrArg (fun y => y.2.2.1) hx) l)).resolve_right (h1 l)
  refine Prod.ext (funext fun a => ?_) ?_
  · rcases a with m | u
    · exact h3 (.inl (m, 0))
    · exact h3 (.inr u)
  · exact (mul_eq_zero.1 (congrFun (congrArg (fun y => y.2.2.2.2.2.2) hx) h)).resolve_right hh

/-- **The symmetries of the memory without output normalization:** the rescalings (ii) of the
columns of `W_V` and the maps (iv) of Proposition 2, with one number for every rotated pair and
every other channel, and one more. -/
theorem mamba3Core_symmetric [Nonempty H] (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Symmetric d (Fintype.card H * Fintype.card V
      + (Fintype.card R + Fintype.card U) + 1) := by
  refine ⟨mamba3Core_analytic hq hk, generic_params.mono fun θ hθ => ?_⟩
  let l : (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ →ₗ[ℝ] (mamba3Core n H R U V εq εk).constPairs θ :=
    ((symDir θ).prod (LinearMap.fst ℝ _ _)).codRestrict _ fun x v t hj =>
      dot_symDir hq hk θ x v t hj
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => ?_
    have h1 : symDir θ x = 0 := congrArg (fun y => (y : _ × _).1) (congrArg Subtype.val hx)
    exact Prod.ext (congrArg (fun y => (y : _ × _).2) (congrArg Subtype.val hx))
      (eq_zero_of_symDir hθ.1 hθ.2 h1)
  have h1 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_prod, Fintype.card_sum,
    ← add_assoc] at h1

/-- The maps (iv) of Proposition 2 do not move the outputs. -/
theorem mamba3Core_fixed [Nonempty H] (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Fixed d (Fintype.card R + Fintype.card U + 1) := by
  refine ⟨mamba3Core_analytic hq hk, generic_params.mono fun θ hθ => ?_⟩
  let l : (R ⊕ U → ℝ) × ℝ →ₗ[ℝ] (mamba3Core n H R U V εq εk).still θ :=
    ((symDir θ).comp (LinearMap.inr ℝ (H × V → ℝ) _)).codRestrict _ fun x v => by
      refine Matrix.ext fun t hj => ?_
      exact (dot_symDir hq hk θ (0, x) v t hj).trans (zero_mul _)
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => ?_
    exact eq_zero_of_symDir (x := (0, x)) hθ.1 hθ.2 (congrArg Subtype.val hx)
  have h1 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
    Fintype.card_sum] at h1

end Directions

end LinearHybrid
