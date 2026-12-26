import LinearHybrid.Layers.Mamba3Motion

/-!
# Special weights of Mamba-3

The weights at which the memory of Mamba-3 is shown to have no other symmetries
(`LinearHybrid/Layers/Mamba3.lean`). The columns of `W_Q` and `W_K` and the columns `w^θ_m` are unit
vectors of different coordinates, and the columns `w^η`, `w^Δ` and `w^a` of all heads are multiples
of one of the columns of `W_Q`, by numbers that are linearly independent over the rational numbers.
So along the inputs `x + λ y`, where `y` is that unit vector, the arguments of the gates grow at
different rates, and the angles of the rotation stay as they are. All biases are zero.

* `oneRowEq_free`: the equations (8) and (9) for one token hold with free numbers in the places of
  `η` and `Δ`.
* `stepOne_ratio`, `stepOne`: so with an output normalization all numbers `ϑ` are zero, the
  arguments of `η` and `Δ` do not move, and the columns of `W_V` move by multiples of themselves.
-/

namespace LinearHybrid

open Matrix SoftmaxHead Mamba3Head
open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {H R U V : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U] {d : Type}
  [Fintype d] [DecidableEq d]

namespace Mamba3Head

/-- **The columns at the special weights** (see the header). -/
def specialW (H : Type) (ι : RotChan R U → d) (κ : R → d) (ρ : V → d) (l₀ : RotChan R U)
    (r : Fin 3 → ℝ) : Matrix d (Mamba3Col H R U V) ℝ := Matrix.of fun i => fun
  | .q l => if i = ι l then 1 else 0
  | .k l => if i = ι l then 1 else 0
  | .v _ j => if i = ρ j then 1 else 0
  | .step _ => if i = ι l₀ then -r 1 else 0
  | .decay _ => if i = ι l₀ then -r 2 else 0
  | .mix _ => if i = ι l₀ then r 0 else 0
  | .angle m => if i = κ m then 1 else 0

/-- The other parameters at the special weights: the gains `γ^Q = 1` and `γ^K = g`, no biases, and
`δ = 1`. -/
def specialE (H : Type) (g : RotChan R U → ℝ) : Mamba3Params H R U :=
  (fun _ => 1, g, 0, 0, 0, fun _ => 1)

variable {ι : RotChan R U → d} {κ : R → d} {ρ : V → d} {l₀ : RotChan R U} {r : Fin 3 → ℝ}
  {g : RotChan R U → ℝ} {εq εk : ℝ} (x : d → ℝ) (h : H)

/-- The products of a row with the special columns. -/
theorem special_mix : (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (.mix h) = x (ι l₀) * r 0 := by
  simp [vecMul, dotProduct, specialW]

theorem special_step : (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (.step h) = x (ι l₀) * -r 1 := by
  simp [vecMul, dotProduct, specialW]

theorem special_decay : (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (.decay h) = x (ι l₀) * -r 2 := by
  simp [vecMul, dotProduct, specialW]

theorem special_v (j : V) : (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (.v h j) = x (ρ j) := by
  simp [vecMul, dotProduct, specialW]

theorem special_mixing :
    mixing (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) h = Real.sigmoid (x (ι l₀) * r 0) := by
  rw [mixing, special_mix]

theorem special_stepSize : stepSize (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
    = softplus (x (ι l₀) * -r 1) := by
  rw [stepSize, special_step]
  exact congrArg softplus (add_zero _)

theorem special_queries : queries εq (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
    = gainRow εq (fun _ => 1) (unitCols ι) x := funext fun _ => add_zero _

theorem special_keys : keys εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
    = gainRow εk g (unitCols ι) x := funext fun _ => add_zero _

theorem special_colθ : x ᵥ* colθ (specialW (V := V) H ι κ ρ l₀ r) = x ᵥ* unitCols κ := rfl

/-- The direction along which the inputs grow. -/
theorem single_vecMul_unitCols :
    (Pi.single (ι l₀) 1 : d → ℝ) ᵥ* unitCols ι ≠ 0 := by
  rw [vecMul_unitCols]
  intro h
  have h1 := congrFun h l₀
  simp at h1

theorem single_vecMul_unitCols_angle (hκ : ∀ m, κ m ≠ ι l₀) :
    (Pi.single (ι l₀) 1 : d → ℝ) ᵥ* unitCols κ = 0 := by
  rw [vecMul_unitCols]
  funext m
  simp [hκ m]

theorem special_ownScore : ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x
    = ∑ l, gainRow εq (fun _ => 1) (unitCols ι) x l * gainRow εk g (unitCols ι) x l := by
  unfold ownScore
  rw [special_queries, special_keys]
  rfl

variable {W' : Matrix d (Mamba3Col H R U V) ℝ} {e' : Mamba3Params H R U}

theorem special_ownScoreDot :
    ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x
      = ∑ l, queriesDot εq (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x l
          * gainRow εk g (unitCols ι) x l
        + ∑ l, gainRow εq (fun _ => 1) (unitCols ι) x l
          * keysDot εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x l := by
  unfold ownScoreDot
  rw [special_queries, special_keys]
  rfl

variable {x h}

/-! ### Poles and analyticity -/

section Poles

variable {α : Type*} [Fintype α] {y : d → ℝ}

theorem rayPole_ownScore (hεq : 0 < εq) (hεk : 0 < εk) (hy : y ᵥ* unitCols ι ≠ 0) :
    RayPole y fun (x : d → ℝ) (_ : α → ℝ) =>
      ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x := by
  simp only [special_ownScore]
  exact .sum _ fun l => (rayPole_gainRow hεq _ hy l).mul (rayPole_gainRow hεk _ hy l)

theorem rayPole_queriesDot (hεq : 0 < εq) (hy : y ᵥ* unitCols ι ≠ 0) (l : RotChan R U) :
    RayPole y fun (x : d → ℝ) (_ : α → ℝ) =>
      queriesDot εq (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x l :=
  (rayPole_gainDot hεq _ _ _ hy l).add (.const _)

theorem rayPole_keysDot (hεk : 0 < εk) (hy : y ᵥ* unitCols ι ≠ 0) (l : RotChan R U) :
    RayPole y fun (x : d → ℝ) (_ : α → ℝ) =>
      keysDot εk (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x l :=
  (rayPole_gainDot hεk _ _ _ hy l).add (.const _)

theorem rayPole_ownScoreDot (hεq : 0 < εq) (hεk : 0 < εk) (hy : y ᵥ* unitCols ι ≠ 0) :
    RayPole y fun (x : d → ℝ) (_ : α → ℝ) =>
      ownScoreDot εq εk (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x := by
  simp only [special_ownScoreDot]
  exact (RayPole.sum _ fun l => (rayPole_queriesDot hεq hy l).mul (rayPole_gainRow hεk _ hy l)).add
    (.sum _ fun l => (rayPole_gainRow hεq _ hy l).mul (rayPole_keysDot hεk hy l))

end Poles

/-! ### The two gates of one token as free numbers -/

/-- Two of the three numbers are linearly independent as well. -/
theorem independent_pair (hr : LinearIndependent ℚ r) {a b : Fin 3}
    (hab : a ≠ b) (σ : Fin 2 → ℝ) (h0 : |σ 0| = r a) (h1 : |σ 1| = r b) :
    LinearIndependent ℚ fun i => |σ i| := by
  have h2 : (fun i => |σ i|) = r ∘ ![a, b] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [h2]
  refine hr.comp _ fun i i' h => ?_
  fin_cases i <;> fin_cases i' <;> simp_all

/-- The products with any matrix are affine along rays. -/
theorem rayPole_product {α : Type*} [Fintype α] {y : d → ℝ} (W : Matrix d (Mamba3Col H R U V) ℝ)
    (c : Mamba3Col H R U V) : RayPole y fun (x : d → ℝ) (_ : α → ℝ) => (x ᵥ* W) c :=
  .affine (r := (y ᵥ* W) c) fun x t => by
    rw [Matrix.add_vecMul, Matrix.smul_vecMul]
    rfl

theorem rayPole_apply {α : Type*} [Fintype α] {y : d → ℝ} (i : d) :
    RayPole y fun (x : d → ℝ) (_ : α → ℝ) => x i := .affine (r := y i) fun _ _ => rfl

/-- **The equation of one token at the special weights,** with the numbers `s = η` and `D = Δ` in
the places of the gates. It is the equation (9) of the paper, and with `c = 0` the equation (8). -/
def OneRowEq (εq εk : ℝ) (ι : RotChan R U → d) (κ : R → d) (ρ : V → d) (l₀ : RotChan R U)
    (r : Fin 3 → ℝ) (g : RotChan R U → ℝ) [Fintype V] (W' : Matrix d (Mamba3Col H R U V) ℝ)
    (e' : Mamba3Params H R U) (h : H) (ϑ : V → ℝ) (c : ℝ) (j : V) (x : d → ℝ) (s D : ℝ) : Prop :=
  (s * (1 - s) * (x ᵥ* W') (.mix h) * D * ownScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x
      + s * ((1 - Real.exp (-D)) * ((x ᵥ* W') (.step h) + e'.2.2.2.2.1 h))
        * ownScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x
      + s * D * ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x
      + e'.2.2.2.2.2 h) * x (ρ j)
    + (s * D * ownScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x + 1) * (x ᵥ* W') (.v h j)
  = (ϑ j + c * ((∑ l, ϑ l * x (ρ l) ^ 2)
        * (s * D * ownScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x + 1) ^ 2))
      * ((s * D * ownScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x + 1) * x (ρ j))

/-- **Step 1:** if the equation holds at the numbers that belong to the input, for all inputs, then
it holds for all numbers. -/
theorem oneRowEq_free [Fintype V] (hεq : 0 < εq) (hεk : 0 < εk) (hr0 : ∀ i, 0 < r i)
    (hr : LinearIndependent ℚ r) {ϑ : V → ℝ} {c : ℝ} {j : V}
    (h1 : ∀ x : d → ℝ, OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ c j x (Real.sigmoid (x (ι l₀) * r 0))
      (softplus (x (ι l₀) * -r 1))) (x : d → ℝ) (s D : ℝ) :
    OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ c j x s D := by
  -- the difference of the two sides as a function of the input and of the numbers
  let y : d → ℝ := Pi.single (ι l₀) 1
  have hy : y ᵥ* unitCols ι ≠ 0 := single_vecMul_unitCols
  let F : (d → ℝ) → (Fin 2 → ℝ) → ℝ := fun x ς =>
    ((ς 0 * (1 - ς 0) * (x ᵥ* W') (.mix h) * ς 1
        * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x
      + ς 0 * ((1 - Real.exp (-ς 1)) * ((x ᵥ* W') (.step h) + e'.2.2.2.2.1 h))
        * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x
      + ς 0 * ς 1 * ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x
      + e'.2.2.2.2.2 h) * x (ρ j)
    + (ς 0 * ς 1 * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1)
      * (x ᵥ* W') (.v h j))
    - (ϑ j + c * ((∑ l, ϑ l * x (ρ l) ^ 2)
        * (ς 0 * ς 1 * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1) ^ 2))
      * ((ς 0 * ς 1 * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1)
        * x (ρ j))
  have hF : ∀ x ς, F x ς = 0 ↔ OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ c j x (ς 0) (ς 1) :=
    fun x ς => sub_eq_zero
  have hpole : RayPole y F := by
    have e1 : RayPole y fun (x : d → ℝ) (_ : Fin 2 → ℝ) =>
        ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x :=
      rayPole_ownScore hεq hεk hy
    have e2 : RayPole y fun (x : d → ℝ) (_ : Fin 2 → ℝ) =>
        ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x :=
      rayPole_ownScoreDot hεq hεk hy
    have e3 : RayPole y fun (_ : d → ℝ) (ς : Fin 2 → ℝ) => 1 - Real.exp (-ς 1) :=
      .number (fun _ ς _ => analyticAt_const.fun_sub ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ) 1).analyticAt ς).fun_neg.rexp) fun _ _ => rfl
    have e4 : RayPole y fun (x : d → ℝ) (ς : Fin 2 → ℝ) =>
        ς 0 * ς 1 * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1 :=
      (((RayPole.coord 0).mul (.coord 1)).mul e1).add (.const 1)
    have e5 : ∀ i, RayPole y fun (x : d → ℝ) (_ : Fin 2 → ℝ) => x i := rayPole_apply
    -- the terms of the left side, and the right side
    have t1 := ((((RayPole.coord (y := y) 0).mul ((RayPole.const 1).sub (.coord 0))).mul
      (rayPole_product W' (.mix h))).mul (.coord 1)).mul e1
    have t2 := ((RayPole.coord (y := y) 0).mul (e3.mul
      ((rayPole_product W' (.step h)).add (.const (e'.2.2.2.2.1 h))))).mul e1
    have t3 := ((RayPole.coord (y := y) 0).mul (.coord 1)).mul e2
    have t4 := (((t1.add t2).add t3).add (.const (e'.2.2.2.2.2 h))).mul (e5 (ρ j))
    have t5 := t4.add (e4.mul (rayPole_product W' (.v h j)))
    have t6 := (RayPole.sum (y := y) Finset.univ fun l =>
      (RayPole.const (ι := Fin 2) (ϑ l)).mul (e5 (ρ l)).sq).mul e4.sq
    exact t5.sub (((RayPole.const (ϑ j)).add ((RayPole.const c).mul t6)).mul (e4.mul (e5 (ρ j))))
  -- the arguments of the gates along the rays
  let kind : Fin 2 → NumKind := ![.sigmoid, .softplus]
  let z : Fin 2 → (d → ℝ) → ℝ := ![fun x => x (ι l₀) * r 0, fun x => x (ι l₀) * -r 1]
  let σ : Fin 2 → ℝ := ![r 0, -r 1]
  have hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * σ i := by
    intro i x t
    fin_cases i
    · simp [z, σ, y, add_mul]
    · simp [z, σ, y, add_mul, add_comm]
  have hσ0 : ∀ i, σ i ≠ 0 := by
    intro i
    fin_cases i
    · exact (hr0 0).ne'
    · exact neg_ne_zero.2 (hr0 1).ne'
  have hσneg : ∀ i, kind i = .softplus → σ i < 0 := by
    intro i hi
    fin_cases i
    · cases hi
    · exact neg_lt_zero.2 (hr0 1)
  have hσ : LinearIndependent ℚ fun i => |σ i| :=
    independent_pair hr (a := 0) (b := 1) (by decide) σ (abs_of_pos (hr0 0))
      ((abs_neg _).trans (abs_of_pos (hr0 1)))
  have h2 : ∀ x, F x (fun i => (kind i).fn (z i x)) = 0 := by
    intro x
    have h3 : (fun i => (kind i).fn (z i x))
        = ![Real.sigmoid (x (ι l₀) * r 0), softplus (x (ι l₀) * -r 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [h3, hF, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h1 x
  have h4 := hpole.eq_zero kind z σ hz hσ0 hσneg hσ h2 x ![s, D]
  rw [hF, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  exact h4

/-! ### What the equation of one token says -/

/-- If a product of two analytic functions is zero and the first is not, then the second is zero. -/
theorem eq_zero_of_mul_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : P → ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x) {x₁ : P} (h1 : f x₁ ≠ 0)
    (h : ∀ x, f x * g x = 0) (x : P) : g x = 0 := by
  have h2 : g =ᶠ[nhds x₁] 0 := ((hf x₁).continuousAt.eventually_ne h1).mono fun z hz =>
    (mul_eq_zero.1 (h z)).resolve_left hz
  have h3 : AnalyticOnNhd ℝ g Set.univ := fun z _ => hg z
  exact h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₁) h2
    (Set.mem_univ x)

/-- Coordinates are analytic. -/
theorem analyticAt_coord (i : d) (x : d → ℝ) : AnalyticAt ℝ (fun x : d → ℝ => x i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).analyticAt x

theorem analyticAt_special_ownScore (hεq : 0 < εq) (hεk : 0 < εk) (x : d → ℝ) :
    AnalyticAt ℝ (ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h) x := by
  have h1 : ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
      = fun x => ∑ l, gainRow εq (fun _ => 1) (unitCols ι) x l * gainRow εk g (unitCols ι) x l :=
    funext fun x => special_ownScore x h
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun l _ =>
    (analyticAt_gainRow hεq _ _ l x).fun_mul (analyticAt_gainRow hεk _ _ l x)

/-- The product `q kᵀ` of one token is not zero for every input. -/
theorem special_ownScore_ne (hεq : 0 < εq) (hεk : 0 < εk) (hι : Function.Injective ι)
    (hg : ∀ l, g l ≠ 0) : ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
      (Pi.single (ι l₀) 1) ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := gainRow_unit hεq (γ := fun _ => (1 : ℝ)) (fun _ => one_ne_zero) hι l₀
  obtain ⟨b, hb, h2⟩ := gainRow_unit hεk hg hι l₀
  rw [special_ownScore, h1, h2, Finset.sum_eq_single l₀]
  · rw [Pi.single_eq_same, Pi.single_eq_same]
    exact mul_ne_zero ha hb
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_mul]
  · exact fun hl => absurd (Finset.mem_univ _) hl

section OneRow

variable [Fintype V] {ϑ : V → ℝ} {c : ℝ}

/-- **With an output normalization all numbers `ϑ` are zero,** equation (9). -/
theorem stepOne_ratio (hεq : 0 < εq) (hεk : 0 < εk) (hι : Function.Injective ι)
    (hρ : Function.Injective ρ) (hg : ∀ l, g l ≠ 0) (hc : 0 < c)
    (h1 : ∀ j x s D, OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ c j x s D) : ϑ = 0 := by
  classical
  funext j
  -- the terms of degree three in the number `s`
  have h2 : ∀ x : d → ℝ, ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x
      * (x (ρ j) * ∑ l, ϑ l * x (ρ l) ^ 2) = 0 := by
    intro x
    have h3 := oneRow_cubic fun s D => h1 j x s D
    have h4 : c * (ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x ^ 2)
        * (ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x
          * (x (ρ j) * ∑ l, ϑ l * x (ρ l) ^ 2)) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left hc.ne'), zero_mul]
    · exact h5
  have ha : ∀ x : d → ℝ, AnalyticAt ℝ (fun x : d → ℝ => ∑ l, ϑ l * x (ρ l) ^ 2) x := fun x =>
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.fun_mul ((analyticAt_coord _ x).fun_pow 2)
  have h3 := eq_zero_of_mul_analytic (analyticAt_special_ownScore hεq hεk)
    (fun x => (analyticAt_coord (ρ j) x).fun_mul (ha x)) (special_ownScore_ne hεq hεk hι hg) h2
  have h4 := eq_zero_of_mul_analytic (analyticAt_coord (ρ j)) ha
    (x₁ := Pi.single (ρ j) 1) (by simp) h3 (Pi.single (ρ j) 1)
  rw [Finset.sum_eq_single j (fun l _ hl => by
    rw [Pi.single_eq_of_ne (hρ.ne hl), zero_pow two_ne_zero, mul_zero])
      (fun hj => absurd (Finset.mem_univ _) hj), Pi.single_eq_same, one_pow, mul_one] at h4
  exact h4

/-- **What one token says** if there are no terms of degree three: the arguments of `η` and `Δ` do
not move, the columns of `W_V` move by multiples of themselves, and `q kᵀ` moves by `δ'` times
itself. -/
theorem stepOne [Nonempty V] (hεq : 0 < εq) (hεk : 0 < εk) (hι : Function.Injective ι)
    (hg : ∀ l, g l ≠ 0) (h1 : ∀ j x s D, OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ 0 j x s D) :
    (∀ x : d → ℝ, (x ᵥ* W') (.mix h) = 0)
      ∧ (∀ x : d → ℝ, (x ᵥ* W') (.step h) + e'.2.2.2.2.1 h = 0)
      ∧ (∀ (x : d → ℝ) j, (x ᵥ* W') (.v h j) = (ϑ j - e'.2.2.2.2.2 h) * x (ρ j))
      ∧ ∀ (x : d → ℝ) j, x (ρ j)
        * (ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x
          - e'.2.2.2.2.2 h * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x)
        = 0 := by
  have h2 := fun j x => oneRow_algebra (ϑ := ϑ j) fun s D => by
    have h3 := h1 j x s D
    rw [OneRowEq, zero_mul, add_zero] at h3
    exact h3
  -- a linear form that is zero where `κ u` is not zero
  have h4 : ∀ f : (d → ℝ) → ℝ, (∀ x, AnalyticAt ℝ f x) → (∀ j x,
      ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x * x (ρ j) * f x = 0) →
      ∀ x, f x = 0 := by
    intro f hf h5 x
    obtain ⟨j⟩ := ‹Nonempty V›
    have h6 := eq_zero_of_mul_analytic (analyticAt_special_ownScore hεq hεk)
      (fun x => (analyticAt_coord (ρ j) x).fun_mul (hf x)) (special_ownScore_ne hεq hεk hι hg)
        fun x => by rw [← mul_assoc]; exact h5 j x
    exact eq_zero_of_mul_analytic (analyticAt_coord (ρ j)) hf (x₁ := Pi.single (ρ j) 1) (by simp)
      h6 x
  exact ⟨h4 _ (analyticAt_vecMul W' _) fun j x => (h2 j x).2.1,
    h4 _ (fun x => (analyticAt_vecMul W' _ x).fun_add analyticAt_const) fun j x => (h2 j x).2.2.1,
    fun x j => (h2 j x).1, fun x j => (h2 j x).2.2.2⟩

end OneRow

end Mamba3Head

end LinearHybrid
