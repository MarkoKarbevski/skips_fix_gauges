import LinearHybrid.Layers.Mamba3Special
import LinearHybrid.Layers.RotatingScores

/-!
# The second token of Mamba-3

The second part of the proof that the memory of Mamba-3 has no other symmetries
(`LinearHybrid/Layers/Mamba3.lean`), at the special weights of
`LinearHybrid/Layers/Mamba3Special.lean`.

* `oneRowEq_of_dot`: an input with one row that is not zero gives the equation of one token.
* `secondEq_free`: after step 1, equation (8) for the second token holds with free numbers in the
  places of `Δ` and `softplus(x w^a)`.
* `stepTwo`: so the column `w^a` does not move, and all scores `q(x) e^{D Θ(x)} k(x₀)ᵀ` move by `δ'`
  times themselves. By `rotatingScores` the matrices, the columns `w^θ_m` and the biases do not
  move, and the gains move by the maps (iv) of Proposition 2.
-/

namespace LinearHybrid

open Matrix SoftmaxHead Mamba3Head
open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

variable {n : ℕ} {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H]
  [DecidableEq R] [DecidableEq U] [DecidableEq V] {d : Type} [Fintype d] [DecidableEq d]

namespace Mamba3Head

variable {ι : RotChan R U → d} {κ : R → d} {ρ : V → d} {l₀ : RotChan R U} {r : Fin 3 → ℝ}
  {g : RotChan R U → ℝ} {εq εk : ℝ} {h : H} {W' : Matrix d (Mamba3Col H R U V) ℝ}
  {e' : Mamba3Params H R U}

/-! ### The equation of one token -/

/-- The weight `η Δ κ + δ` at the special weights. -/
theorem special_ownWeight (x : d → ℝ) :
    ownWeight εq εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
      = Real.sigmoid (x (ι l₀) * r 0) * softplus (x (ι l₀) * -r 1)
        * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1 := by
  rw [ownWeight_eq, special_mixing, special_stepSize]
  rfl

/-- **An input with one row that is not zero** gives the equation of one token, at the numbers that
belong to this row. -/
theorem oneRowEq_of_dot (hK : (mamba3Core n H R U V εq εk).Analytic) (hεq : 0 < εq) (hεk : 0 < εk)
    {t : Fin n} {ϑ : V → ℝ} {c : ℝ}
    (hE : ∀ v j, (mamba3Core n H R U V εq εk).dot (specialW H ι κ ρ l₀ r, specialE H g) v
        (W', e') t (h, j)
      = (ϑ j + c * ∑ l, ϑ l * (mamba3Core n H R U V εq εk).val
          (specialW H ι κ ρ l₀ r, specialE H g) v t (h, l) ^ 2)
        * (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g) v t (h, j))
    (j : V) (x : d → ℝ) : OneRowEq εq εk ι κ ρ l₀ r g W' e' h ϑ c j x
      (Real.sigmoid (x (ι l₀) * r 0)) (softplus (x (ι l₀) * -r 1)) := by
  let v : Matrix (Fin n) d ℝ := fun s => if s = t then x else 0
  have hv : ∀ s < t, v s = 0 := fun s hs => ite_eq_right hs.ne
  have ht : v t = x := ite_eq_left rfl
  have h1 := hE v j
  rw [dot_oneRow hK hεq hεk _ _ _ _ hv, ht] at h1
  have h2 : ∀ l, (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g)
      v t (h, l) = (Real.sigmoid (x (ι l₀) * r 0) * softplus (x (ι l₀) * -r 1)
        * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x + 1) * x (ρ l) := by
    intro l
    rw [val_oneRow _ hv, ht]
    exact congrArg₂ (· * ·) (special_ownWeight x) (special_v x h l)
  simp only [h2, special_mixing, special_stepSize, special_ownWeight, special_v] at h1
  unfold OneRowEq
  rw [h1]
  congr 3
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### The equation of the second token -/

/-- **The equation of the second token at the special weights,** with the numbers `D = Δ` and `A =
softplus(x w^a)` in the places of the gates, after the numbers that are not zero are divided out. -/
noncomputable def secondEq (εq εk : ℝ) (ι : RotChan R U → d) (κ : R → d) (ρ : V → d)
    (l₀ : RotChan R U) (r : Fin 3 → ℝ) (g : RotChan R U → ℝ) (W' : Matrix d (Mamba3Col H R U V) ℝ)
    (e' : Mamba3Params H R U) (h : H) (x x₀ : d → ℝ) (D A : ℝ) : ℝ :=
  turnScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x x₀ D
    - (1 - Real.exp (-A)) * (x ᵥ* W') (.decay h) * D
      * turnScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x x₀ D
    - e'.2.2.2.2.2 h * turnScore εq εk (specialW H ι κ ρ l₀ r) (specialE H g) h x x₀ D

/-- The product `(q M) kᵀ`, as a sum. -/
theorem form_eq_sum {K : Type*} [Fintype K] (q k : K → ℝ) (M : Matrix K K ℝ) :
    (q ᵥ* M) ⬝ᵥ k = ∑ l', (∑ l, q l * M l l') * k l' := rfl

/-- The scores are analytic in the row of the first token. -/
theorem analyticAt_secondEq (hεk : 0 < εk) (x : d → ℝ) (D A : ℝ) (x₀ : d → ℝ) :
    AnalyticAt ℝ (fun x₀ => secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ D A) x₀ := by
  have h1 : ∀ q : RotChan R U → ℝ, AnalyticAt ℝ (fun x₀ : d → ℝ =>
      q ⬝ᵥ keys εk (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h) x₀ := fun q => by
    simp only [special_keys]
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.fun_mul (analyticAt_gainRow hεk _ _ l x₀)
  have h2 : ∀ q : RotChan R U → ℝ, AnalyticAt ℝ (fun x₀ : d → ℝ =>
      q ⬝ᵥ keysDot εk (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x₀) x₀ := fun q =>
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.fun_mul ((analyticAt_gainDot hεk _ _ _ _ l x₀).fun_add analyticAt_const)
  exact ((((h1 _).fun_add (h1 _)).fun_add (h2 _)).fun_sub (analyticAt_const.fun_mul (h1 _))).fun_sub
    (analyticAt_const.fun_mul (h1 _))

/-- **The second token gives this equation** at the numbers that belong to its row, if step 1 holds.
-/
theorem secondEq_of_dot (hK : (mamba3Core n H R U V εq εk).Analytic) (hεq : 0 < εq) (hεk : 0 < εk)
    (hn : 2 ≤ n) {ϑ : V → ℝ} (j : V) (hm : ∀ x : d → ℝ, (x ᵥ* W') (.mix h) = 0)
    (hs : ∀ x : d → ℝ, (x ᵥ* W') (.step h) + e'.2.2.2.2.1 h = 0)
    (hv : ∀ x : d → ℝ, (x ᵥ* W') (.v h j) = (ϑ j - e'.2.2.2.2.2 h) * x (ρ j))
    (hκ : ∀ x : d → ℝ, x (ρ j)
      * (ownScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x
        - e'.2.2.2.2.2 h * ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x) = 0)
    (hE : ∀ v, (mamba3Core n H R U V εq εk).dot (specialW H ι κ ρ l₀ r, specialE H g) v
        (W', e') ⟨1, hn⟩ (h, j)
      = ϑ j
        * (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g) v ⟨1, hn⟩ (h, j))
    (x x₀ : d → ℝ) : secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ (softplus (x (ι l₀) * -r 1))
      (softplus (x (ι l₀) * -r 2)) = 0 := by
  -- the equation, times the value of the first token
  have h1 : ∀ x₀ : d → ℝ, x₀ (ρ j) * secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀
      (softplus (x (ι l₀) * -r 1)) (softplus (x (ι l₀) * -r 2)) = 0 := by
    intro x₀
    let v : Matrix (Fin n) d ℝ := fun s => if s = ⟨1, hn⟩ then x else x₀
    have hx : v ⟨1, hn⟩ = x := ite_eq_left rfl
    have hx₀ : v ⟨0, zero_lt_two.trans_le hn⟩ = x₀ :=
      ite_eq_right fun h0 => zero_ne_one (Fin.ext_iff.1 h0)
    have h4 := special_v (V := V) (ι := ι) (κ := κ) (ρ := ρ) (l₀ := l₀) (r := r) x h j
    have h5 := special_v (V := V) (ι := ι) (κ := κ) (ρ := ρ) (l₀ := l₀) (r := r) x₀ h j
    have h8 : (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g) v
          ⟨1, hn⟩ (h, j)
        = firstWeight εq εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r)
            (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h * x₀ (ρ j)
          + ownWeight εq εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h * x (ρ j) := by
      rw [val_second hn, hx, hx₀]
      exact congrArg₂ (· + ·) (congrArg _ h5) (congrArg _ h4)
    have h2 := hE v
    rw [dot_second hK hεq hεk hn _ _ _ _ v h j hm hs hx hx₀, h8] at h2
    -- the factor that is not zero
    let P : ℝ := forget (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
      * (mixing (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) h
          * stepSize (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
        + (1 - mixing (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) h)
          * stepSize (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h)
    have hP : 0 < P := mul_pos (Real.exp_pos _) (add_pos
      (mul_pos (Real.sigmoid_pos _) (softplus_pos _))
        (mul_pos (sub_pos.2 (Real.sigmoid_lt_one _)) (softplus_pos _)))
    have h3 : firstWeight εq εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r)
        (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h
      = P * turnScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x x₀
          (stepSize (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h) := rfl
    refine (mul_eq_zero.1 (?_ : P * _ = 0)).resolve_left hP.ne'
    have h6 := hκ x
    rw [h3, h4, h5, hv x, hv x₀, ownWeight_eq, special_decay] at h2
    rw [← special_stepSize (V := V) (H := H) (ι := ι) (κ := κ) (ρ := ρ) (l₀ := l₀) (r := r)
      (g := g) x h, secondEq]
    have h7 : (specialE H g : Mamba3Params H R U).2.2.2.2.2 h = 1 := rfl
    rw [h7] at h2
    linear_combination h2 - mixing (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) h
      * stepSize (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h * h6
  exact eq_zero_of_mul_analytic (analyticAt_coord (ρ j)) (analyticAt_secondEq hεk x _ _)
    (x₁ := Pi.single (ρ j) 1) (by simp) h1 x₀

/-! ### Free numbers for the second token -/

section Poles

variable {y : d → ℝ}

/-- A score `(q M) kᵀ` has at most a pole if the query and the matrix have at most poles. -/
theorem rayPole_form {K α : Type*} [Fintype K] [Fintype α] {q : (d → ℝ) → K → ℝ}
    {M : (d → ℝ) → (α → ℝ) → Matrix K K ℝ} (hq : ∀ l, RayPole y fun x (_ : α → ℝ) => q x l)
    (hM : ∀ l l', RayPole y fun x ς => M x ς l l') (k : K → ℝ) :
    RayPole y fun x (ς : α → ℝ) => (q x ᵥ* M x ς) ⬝ᵥ k :=
  .sum _ fun l' => (RayPole.sum _ fun l => (hq l).mul (hM l l')).mul (.const (k l'))

/-- Angles that stay the same along the rays: the rotation is an analytic function of the number
`Δ`. -/
theorem rayPole_rot {w : Matrix d R ℝ} (hy : y ᵥ* w = 0) (b : ℝ) (l l' : RotChan R U) :
    RayPole y fun (x : d → ℝ) (ς : Fin 2 → ℝ) =>
      (rot (fun m => (ς 0 • (x ᵥ* w)) m + b) : Matrix (RotChan R U) (RotChan R U) ℝ) l l' :=
  .number (fun x ς _ => analyticAt_rot (fun m => ((((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 0).analyticAt ς).fun_mul analyticAt_const).fun_add
        analyticAt_const)) l l') fun x t => by
    have h1 : (x + t • y) ᵥ* w = x ᵥ* w := by
      rw [Matrix.add_vecMul, Matrix.smul_vecMul, hy, smul_zero, add_zero]
    rw [h1]

/-- The motion of the rotation has at most a pole. -/
theorem rayPole_rotDot {w : Matrix d R ℝ} (hy : y ᵥ* w = 0) (w' : Matrix d R ℝ)
    (l l' : RotChan R U) : RayPole y fun (x : d → ℝ) (ς : Fin 2 → ℝ) =>
      (rotDot (ς 0 • (x ᵥ* w)) (ς 0 • (x ᵥ* w')) : Matrix (RotChan R U) (RotChan R U) ℝ) l l' := by
  refine RayPole.mul (F := fun x ς => onPairs (ς 0 • (x ᵥ* w')) l) ?_ (rayPole_rot hy _ l l')
  rcases l with ⟨m, a⟩ | u
  · exact (RayPole.coord 0).mul (rayPole_vecMul w' m)
  · exact .const 0

end Poles

/-- **The equation of the second token holds for all numbers** `Δ` and `softplus(x w^a)`, if it
holds at the numbers that belong to the input, for all inputs. -/
theorem secondEq_free (hεq : 0 < εq) (hκ : ∀ m, κ m ≠ ι l₀) (hr0 : ∀ i, 0 < r i)
    (hr : LinearIndependent ℚ r) (x₀ : d → ℝ)
    (h1 : ∀ x : d → ℝ, secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ (softplus (x (ι l₀) * -r 1))
      (softplus (x (ι l₀) * -r 2)) = 0) (x : d → ℝ) (D A : ℝ) :
    secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ D A = 0 := by
  let y : d → ℝ := Pi.single (ι l₀) 1
  have hy : y ᵥ* unitCols ι ≠ 0 := single_vecMul_unitCols
  have hyκ : y ᵥ* colθ (specialW (V := V) H ι κ ρ l₀ r) = 0 := single_vecMul_unitCols_angle hκ
  let F : (d → ℝ) → (Fin 2 → ℝ) → ℝ := fun x ς =>
    secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ (ς 0) (ς 1)
  have hpole : RayPole y F := by
    -- the queries, their motion, and the two matrices
    have hq : ∀ l, RayPole y fun x (_ : Fin 2 → ℝ) =>
        queries εq (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h l := by
      simp only [special_queries]
      exact fun l => rayPole_gainRow hεq _ hy l
    have hq' : ∀ l, RayPole y fun x (_ : Fin 2 → ℝ) =>
        queriesDot εq (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x l :=
      rayPole_queriesDot hεq hy
    have hM : ∀ l l' : RotChan R U, RayPole y fun x (ς : Fin 2 → ℝ) =>
        (rot (ς 0 • (x ᵥ* colθ (specialW (V := V) H ι κ ρ l₀ r))) :
          Matrix (RotChan R U) (RotChan R U) ℝ) l l' := by
      have h2 := rayPole_rot (R := R) (U := U) hyκ 0
      simp only [add_zero] at h2
      exact h2
    have t1 := rayPole_form hq' hM
      (keys εk (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h)
    have t2 := rayPole_form hq (rayPole_rotDot (R := R) (U := U) hyκ (colθ W'))
      (keys εk (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h)
    have t3 := rayPole_form hq hM
      (keysDot εk (specialW (V := V) H ι κ ρ l₀ r) W' (specialE H g) e' h x₀)
    have t4 := rayPole_form hq hM
      (keys εk (x₀ ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h)
    have t5 : RayPole y fun (_ : d → ℝ) (ς : Fin 2 → ℝ) => 1 - Real.exp (-ς 1) :=
      .number (fun _ ς _ => analyticAt_const.fun_sub ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ) 1).analyticAt ς).fun_neg.rexp) fun _ _ => rfl
    exact (((t1.add t2).add t3).sub (((t5.mul (rayPole_product W' (.decay h))).mul (.coord 0)).mul
      t4)).sub ((RayPole.const (e'.2.2.2.2.2 h)).mul t4)
  let kind : Fin 2 → NumKind := fun _ => .softplus
  let z : Fin 2 → (d → ℝ) → ℝ := ![fun x => x (ι l₀) * -r 1, fun x => x (ι l₀) * -r 2]
  let σ : Fin 2 → ℝ := ![-r 1, -r 2]
  have hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * σ i := by
    intro i x t
    fin_cases i <;> simp [z, σ, y, add_mul, add_comm]
  have hσneg : ∀ i, σ i < 0 := by
    intro i
    fin_cases i
    · exact neg_lt_zero.2 (hr0 1)
    · exact neg_lt_zero.2 (hr0 2)
  have hσ : LinearIndependent ℚ fun i => |σ i| :=
    independent_pair hr (a := 1) (b := 2) (by decide) σ
      ((abs_neg _).trans (abs_of_pos (hr0 1))) ((abs_neg _).trans (abs_of_pos (hr0 2)))
  have h2 : ∀ x, F x (fun i => (kind i).fn (z i x)) = 0 := h1
  exact hpole.eq_zero kind z σ hz (fun i => (hσneg i).ne) (fun i _ => hσneg i) hσ h2 x ![D, A]

/-! ### What the second token says -/

/-- The score with the number `D = 1` is analytic in the row of the second token. -/
theorem analyticAt_turnScore (hεq : 0 < εq) (x₀ x : d → ℝ) : AnalyticAt ℝ (fun x =>
    turnScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x x₀ 1) x := by
  have h1 : ∀ l, AnalyticAt ℝ (fun x : d → ℝ =>
      queries εq (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h l) x := by
    simp only [special_queries]
    exact fun l => analyticAt_gainRow hεq _ _ l x
  have h2 : ∀ l l' : RotChan R U, AnalyticAt ℝ (fun x : d → ℝ =>
      (rot ((1 : ℝ) • (x ᵥ* colθ (specialW (V := V) H ι κ ρ l₀ r))) :
        Matrix (RotChan R U) (RotChan R U) ℝ) l l') x := fun l l' =>
    analyticAt_rot (fun m => analyticAt_const.fun_mul (analyticAt_vecMul _ m x)) l l'
  exact Finset.analyticAt_fun_sum _ fun l' _ =>
    (Finset.analyticAt_fun_sum _ fun l _ => (h1 l).fun_mul (h2 l l')).fun_mul analyticAt_const

/-- **What the second token says:** the column `w^a` does not move, and neither do the matrices, the
columns `w^θ_m` and the biases, and the gains move by the maps (iv) of Proposition 2. -/
theorem stepTwo (hεq : 0 < εq) (hεk : 0 < εk) (hι : Function.Injective (Sum.elim ι κ))
    (hg : ∀ l, 0 < g l) (hg2 : ∀ l j, l ≠ j → g l ^ 2 ≠ g j ^ 2)
    (h1 : ∀ x x₀ D A, secondEq εq εk ι κ ρ l₀ r g W' e' h x x₀ D A = 0) :
    (∀ x : d → ℝ, (x ᵥ* W') (.decay h) = 0) ∧ colQ W' = 0 ∧ colK W' = 0 ∧ colθ W' = 0
      ∧ e'.2.2.1 h = 0 ∧ e'.2.2.2.1 h = 0 ∧ ∃ μ : RotChan R U → ℝ,
        (∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1))) ∧ (∀ l, e'.2.1 l = g l * μ l) ∧
          ∀ l, e'.1 l = e'.2.2.2.2.2 h - μ l := by
  have hι' : Function.Injective ι := hι.comp Sum.inl_injective
  -- the scores move by `δ'` times themselves
  have h2 : ∀ x x₀ D, turnScoreDot εq εk (specialW H ι κ ρ l₀ r) W' (specialE H g) e' h x x₀ D
      = e'.2.2.2.2.2 h
        * turnScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x x₀ D := by
    intro x x₀ D
    have h3 := h1 x x₀ D 0
    rw [secondEq, neg_zero, Real.exp_zero, sub_self, zero_mul, zero_mul, zero_mul, sub_zero] at h3
    exact sub_eq_zero.1 h3
  refine ⟨?_, ?_⟩
  · -- the column `w^a`
    have h3 : ∀ x x₀ : d → ℝ,
        turnScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) h x x₀ 1
        * (x ᵥ* W') (.decay h) = 0 := by
      intro x x₀
      have h4 := h1 x x₀ 1 1
      rw [secondEq, h2] at h4
      have h5 : (0 : ℝ) < 1 - Real.exp (-1) := by
        have h6 : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
        rw [Real.exp_zero] at h6
        linarith
      refine (mul_eq_zero.1 (?_ : (1 - Real.exp (-1)) * _ = 0)).resolve_left h5.ne'
      linear_combination -h4
    refine eq_zero_of_mul_analytic (analyticAt_turnScore hεq (Pi.single (ι l₀) 1))
      (analyticAt_vecMul W' _) (x₁ := Pi.single (ι l₀) 1) ?_ fun x => h3 x _
    have h4 : (Pi.single (ι l₀) 1 : d → ℝ) ᵥ* colθ (specialW (V := V) H ι κ ρ l₀ r) = 0 :=
      single_vecMul_unitCols_angle fun m hm => Sum.inr_ne_inl (hι (a₁ := .inr m) (a₂ := .inl l₀) hm)
    rw [turnScore, h4, smul_zero, rot_zero, Matrix.vecMul_one]
    exact special_ownScore_ne hεq hεk hι' fun l => (hg l).ne'
  · -- the matrices, the columns `w^θ_m`, the biases and the gains
    have hW : Function.Surjective fun x : d → ℝ => (x ᵥ* unitCols ι, x ᵥ* unitCols κ) := by
      rintro ⟨a, b⟩
      obtain ⟨x, hx⟩ := hι.surjective_comp_right (γ := ℝ) (Sum.elim a b)
      refine ⟨x, Prod.ext ?_ ?_⟩
      · exact (vecMul_unitCols ι x).trans (funext fun l => congrFun hx (.inl l))
      · exact (vecMul_unitCols κ x).trans (funext fun m => congrFun hx (.inr m))
    have h3 := rotatingScores hεq hεk hW (unitCols_surjective hι') (γQ := fun _ => 1) (γK := g)
      (fun _ => one_ne_zero) (fun l => (hg l).ne') (fun l j hlj => by
        rw [mul_one, mul_one]
        exact hg2 l j hlj) (WQ' := colQ W') (WK' := colK W') (wθ' := colθ W') (γQ' := e'.1)
      (γK' := e'.2.1) (bQ' := e'.2.2.1 h) (bK' := e'.2.2.2.1 h) (τ := e'.2.2.2.2.2 h) ?_
    · obtain ⟨hQ, hK, hθ, hbQ, hbK, μ, hμ, hγK, hγQ⟩ := h3
      exact ⟨hQ, hK, hθ, hbQ, hbK, μ, hμ, hγK, fun l => (hγQ l).trans (one_mul _)⟩
    · intro x x₀ D
      -- the angles along the line of weights
      have h4 : ∀ m, HasDerivAt (fun s : ℝ => (D • (x ᵥ* (unitCols κ + s • colθ W'))) m)
          ((D • (x ᵥ* colθ W')) m) 0 := by
        intro m
        have h5 : ∀ s : ℝ, (D • (x ᵥ* (unitCols κ + s • colθ W'))) m
            = D * (x ᵥ* unitCols κ) m + s * (D * (x ᵥ* colθ W') m) := fun s => by
          rw [Matrix.vecMul_add, Matrix.vecMul_smul]
          show D * (_ + s * _) = _
          ring
        simp only [h5]
        exact hasDerivAt_affine _ _
      have h5 := hasDerivAt_turn (W := specialW (V := V) H ι κ ρ l₀ r) (W' := W')
        (e := specialE H g) (e' := e') (h := h) (x := x) (x₀ := x₀) hεq hεk h4
      -- the rows with biases
      have h6 : ∀ s : ℝ, queries εq (x ᵥ* (specialW (V := V) H ι κ ρ l₀ r + s • W'))
          (specialE H g + s • e') h
          = gainRow εq ((fun _ => 1) + s • e'.1) (unitCols ι + s • colQ W') x + s • e'.2.2.1 h :=
        fun s => funext fun l => congrArg (_ + ·) (zero_add _)
      have h7 : ∀ s : ℝ, keys εk (x₀ ᵥ* (specialW (V := V) H ι κ ρ l₀ r + s • W'))
          (specialE H g + s • e') h
          = gainRow εk (g + s • e'.2.1) (unitCols ι + s • colK W') x₀ + s • e'.2.2.2.1 h :=
        fun s => funext fun l => congrArg (_ + ·) (zero_add _)
      simp only [h6, h7, zero_smul, add_zero] at h5
      refine h5.congr_deriv ?_
      have h8 := h2 x x₀ D
      rw [turnScore, special_keys, special_queries] at h8
      exact h8

end Mamba3Head

end LinearHybrid
