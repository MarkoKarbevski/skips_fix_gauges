import LinearHybrid.Layers.Mamba3Rows

/-!
# The motions of the outputs of Mamba-3

The motions of the numbers of one token (`LinearHybrid/Layers/Mamba3Defs.lean`) along a line of
weights, and those of the outputs at an input with one row that is not zero and at the second token.

* `dot_oneRow`: the motion of `o_t = (η Δ q kᵀ + δ) x W_V`.
* `dot_second`: the motion of the second output, if the arguments of `η` and `Δ` do not move.
-/

namespace LinearHybrid

open Matrix SoftmaxHead Mamba3Head
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H]
  [DecidableEq R] [DecidableEq U] [DecidableEq V] {εq εk : ℝ} {d : Type} [Fintype d]

namespace Mamba3Head

/-- The matrix `W_Q`. -/
def colQ (W : Matrix d (Mamba3Col H R U V) ℝ) : Matrix d (RotChan R U) ℝ :=
  Matrix.of fun i l => W i (.q l)

/-- The matrix `W_K`. -/
def colK (W : Matrix d (Mamba3Col H R U V) ℝ) : Matrix d (RotChan R U) ℝ :=
  Matrix.of fun i l => W i (.k l)

/-- The columns `w^θ_m`. -/
def colθ (W : Matrix d (Mamba3Col H R U V) ℝ) : Matrix d R ℝ := Matrix.of fun i m => W i (.angle m)

variable (εq εk) (W W' : Matrix d (Mamba3Col H R U V) ℝ) (e e' : Mamba3Params H R U) (h : H)
  (x x₀ : d → ℝ)

/-- The motion of the queries. -/
noncomputable def queriesDot : RotChan R U → ℝ := fun l =>
  gainDot εq e.1 e'.1 (colQ W) (colQ W') x l + e'.2.2.1 h l

/-- The motion of the keys. -/
noncomputable def keysDot : RotChan R U → ℝ := fun l =>
  gainDot εk e.2.1 e'.2.1 (colK W) (colK W') x l + e'.2.2.2.1 h l

/-- The product `κ = q kᵀ` of the query and the key of one token. -/
noncomputable def ownScore : ℝ := queries εq (x ᵥ* W) e h ⬝ᵥ keys εk (x ᵥ* W) e h

/-- The motion of `κ`. -/
noncomputable def ownScoreDot : ℝ := queriesDot εq W W' e e' h x ⬝ᵥ keys εk (x ᵥ* W) e h
  + queries εq (x ᵥ* W) e h ⬝ᵥ keysDot εk W W' e e' h x

/-- The score of the row `x` for the row `x₀` with the number `D` in the place of `Δ`,
`q(x) e^{D Θ(x)} k(x₀)ᵀ`. -/
noncomputable def turnScore (D : ℝ) : ℝ :=
  (queries εq (x ᵥ* W) e h ᵥ* rot (D • (x ᵥ* colθ W))) ⬝ᵥ keys εk (x₀ ᵥ* W) e h

/-- The motion of `turnScore` at a fixed number `D`. -/
noncomputable def turnScoreDot (D : ℝ) : ℝ :=
  (queriesDot εq W W' e e' h x ᵥ* rot (D • (x ᵥ* colθ W))) ⬝ᵥ keys εk (x₀ ᵥ* W) e h
  + (queries εq (x ᵥ* W) e h ᵥ* rotDot (D • (x ᵥ* colθ W)) (D • (x ᵥ* colθ W')))
    ⬝ᵥ keys εk (x₀ ᵥ* W) e h
  + (queries εq (x ᵥ* W) e h ᵥ* rot (D • (x ᵥ* colθ W))) ⬝ᵥ keysDot εk W W' e e' h x₀

variable {εq εk W W' e e' h x x₀}

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] in
/-- The products `x W` along a line of weights. -/
theorem hasDerivAt_vecMul_line (c : Mamba3Col H R U V) :
    HasDerivAt (fun s : ℝ => (x ᵥ* (W + s • W')) c) ((x ᵥ* W') c) 0 := by
  have h2 : ∀ s : ℝ, (x ᵥ* (W + s • W')) c = (x ᵥ* W) c + s * (x ᵥ* W') c := fun s => by
    rw [Matrix.vecMul_add, Matrix.vecMul_smul]
    rfl
  simp only [h2]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((x ᵥ* W') c)).const_add ((x ᵥ* W) c)

/-- A number of the other parameters along a line. -/
theorem hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
theorem hasDerivAt_queries (hεq : 0 < εq) (l : RotChan R U) :
    HasDerivAt (fun s : ℝ => queries εq (x ᵥ* (W + s • W')) (e + s • e') h l)
      (queriesDot εq W W' e e' h x l) 0 :=
  (hasDerivAt_gainRow hεq e.1 e'.1 (colQ W) (colQ W') x l).fun_add
    (hasDerivAt_affine (e.2.2.1 h l) (e'.2.2.1 h l))

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
theorem hasDerivAt_keys (hεk : 0 < εk) (l : RotChan R U) :
    HasDerivAt (fun s : ℝ => keys εk (x ᵥ* (W + s • W')) (e + s • e') h l)
      (keysDot εk W W' e e' h x l) 0 :=
  (hasDerivAt_gainRow hεk e.2.1 e'.2.1 (colK W) (colK W') x l).fun_add
    (hasDerivAt_affine (e.2.2.2.1 h l) (e'.2.2.2.1 h l))

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
theorem hasDerivAt_ownScore (hεq : 0 < εq) (hεk : 0 < εk) :
    HasDerivAt (fun s : ℝ => ownScore εq εk (W + s • W') (e + s • e') h x)
      (ownScoreDot εq εk W W' e e' h x) 0 := by
  have h1 : ∀ l : RotChan R U, HasDerivAt (fun s : ℝ =>
      queries εq (x ᵥ* (W + s • W')) (e + s • e') h l
      * keys εk (x ᵥ* (W + s • W')) (e + s • e') h l)
      (queriesDot εq W W' e e' h x l * keys εk (x ᵥ* W) e h l
        + queries εq (x ᵥ* W) e h l * keysDot εk W W' e e' h x l) 0 := fun l => by
    have h2 := (hasDerivAt_queries (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x)
      hεq l).fun_mul
        (hasDerivAt_keys (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x) hεk l)
    simpa only [zero_smul, add_zero] using h2
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h1 l
  rw [Finset.sum_add_distrib] at h3
  exact h3

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] in
theorem hasDerivAt_mixing : HasDerivAt (fun s : ℝ => mixing (x ᵥ* (W + s • W')) h)
    (mixing (x ᵥ* W) h * (1 - mixing (x ᵥ* W) h) * (x ᵥ* W') (.mix h)) 0 := by
  have h1 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ)
    (hasDerivAt_vecMul_line (W := W) (W' := W') (x := x) (.mix h))
  simp only [zero_smul, add_zero] at h1
  exact h1

omit [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U]
  [DecidableEq V] in
theorem hasDerivAt_stepSize :
    HasDerivAt (fun s : ℝ => stepSize (x ᵥ* (W + s • W')) (e + s • e') h)
      ((1 - Real.exp (-stepSize (x ᵥ* W) e h)) * ((x ᵥ* W') (.step h) + e'.2.2.2.2.1 h)) 0 := by
  have h1 := (hasDerivAt_softplus _).comp (0 : ℝ)
    ((hasDerivAt_vecMul_line (W := W) (W' := W') (x := x) (.step h)).fun_add
      (hasDerivAt_affine (e.2.2.2.2.1 h) (e'.2.2.2.2.1 h)))
  simp only [zero_smul, add_zero, zero_mul, sigmoid_eq_softplus] at h1
  exact h1

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
/-- **The motion of** `η Δ κ + δ`, in the form of `oneRow_algebra`. -/
theorem hasDerivAt_ownWeight (hεq : 0 < εq) (hεk : 0 < εk) :
    HasDerivAt (fun s : ℝ => ownWeight εq εk (x ᵥ* (W + s • W')) (e + s • e') h)
      (mixing (x ᵥ* W) h * (1 - mixing (x ᵥ* W) h) * (x ᵥ* W') (.mix h) * stepSize (x ᵥ* W) e h
          * ownScore εq εk W e h x
        + mixing (x ᵥ* W) h * ((1 - Real.exp (-stepSize (x ᵥ* W) e h))
          * ((x ᵥ* W') (.step h) + e'.2.2.2.2.1 h)) * ownScore εq εk W e h x
        + mixing (x ᵥ* W) h * stepSize (x ᵥ* W) e h * ownScoreDot εq εk W W' e e' h x
        + e'.2.2.2.2.2 h) 0 := by
  have h1 := hasDerivAt_mixing (W := W) (W' := W') (h := h) (x := x)
  have h2 := hasDerivAt_stepSize (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x)
  have h3 := hasDerivAt_ownScore (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x) hεq hεk
  have h4 := ((h1.fun_mul h2).fun_mul h3).fun_add
    (hasDerivAt_affine (e.2.2.2.2.2 h) (e'.2.2.2.2.2 h))
  simp only [zero_smul, add_zero] at h4
  refine h4.congr_deriv ?_
  ring

end Mamba3Head

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] in
/-- The weight `η Δ κ + δ`. -/
theorem ownWeight_eq (W : Matrix d (Mamba3Col H R U V) ℝ) (e : Mamba3Params H R U) (h : H)
    (x : d → ℝ) : ownWeight εq εk (x ᵥ* W) e h
      = mixing (x ᵥ* W) h * stepSize (x ᵥ* W) e h * ownScore εq εk W e h x + e.2.2.2.2.2 h := rfl

/-- **The motion of the outputs of a token before which all rows are zero.** -/
theorem dot_oneRow (hK : (mamba3Core n H R U V εq εk).Analytic) (hεq : 0 < εq) (hεk : 0 < εk)
    (W W' : Matrix d (Mamba3Col H R U V) ℝ) (e e' : Mamba3Params H R U) {v : Matrix (Fin n) d ℝ}
    {t : Fin n} (hv : ∀ s < t, v s = 0) (h : H) (j : V) :
    (mamba3Core n H R U V εq εk).dot (W, e) v (W', e') t (h, j)
      = (mixing (v t ᵥ* W) h * (1 - mixing (v t ᵥ* W) h) * (v t ᵥ* W') (.mix h)
            * stepSize (v t ᵥ* W) e h * ownScore εq εk W e h (v t)
          + mixing (v t ᵥ* W) h * ((1 - Real.exp (-stepSize (v t ᵥ* W) e h))
            * ((v t ᵥ* W') (.step h) + e'.2.2.2.2.1 h)) * ownScore εq εk W e h (v t)
          + mixing (v t ᵥ* W) h * stepSize (v t ᵥ* W) e h
            * ownScoreDot εq εk W W' e e' h (v t) + e'.2.2.2.2.2 h) * (v t ᵥ* W) (.v h j)
        + ownWeight εq εk (v t ᵥ* W) e h * (v t ᵥ* W') (.v h j) := by
  have h1 := hK.hasDerivAt_line (W, e) (W', e') v t (h, j)
  have h2 := (hasDerivAt_ownWeight (W := W) (W' := W') (e := e) (e' := e') (h := h)
    (x := v t) hεq hεk).fun_mul (hasDerivAt_vecMul_line (W := W) (W' := W') (x := v t) (.v h j))
  simp only [zero_smul, add_zero] at h2
  exact h1.unique (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => val_oneRow (W + s • W', e + s • e') hv h j))

/-! ### The second token -/

namespace Mamba3Head

variable {W W' : Matrix d (Mamba3Col H R U V) ℝ} {e e' : Mamba3Params H R U} {h : H}
  {x x₀ : d → ℝ}

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] in
/-- The motion of a score with a rotation whose angles move. -/
theorem hasDerivAt_turn (hεq : 0 < εq) (hεk : 0 < εk) {φ : ℝ → R → ℝ} {ψ : R → ℝ}
    (hφ : ∀ m, HasDerivAt (fun s => φ s m) (ψ m) 0) :
    HasDerivAt (fun s : ℝ => (queries εq (x ᵥ* (W + s • W')) (e + s • e') h ᵥ* rot (φ s))
        ⬝ᵥ keys εk (x₀ ᵥ* (W + s • W')) (e + s • e') h)
      ((queriesDot εq W W' e e' h x ᵥ* rot (φ 0)) ⬝ᵥ keys εk (x₀ ᵥ* W) e h
        + (queries εq (x ᵥ* W) e h ᵥ* rotDot (φ 0) ψ) ⬝ᵥ keys εk (x₀ ᵥ* W) e h
        + (queries εq (x ᵥ* W) e h ᵥ* rot (φ 0)) ⬝ᵥ keysDot εk W W' e e' h x₀) 0 := by
  -- one entry of the query times the rotation
  have h1 : ∀ l' : RotChan R U, HasDerivAt (fun s : ℝ =>
      (queries εq (x ᵥ* (W + s • W')) (e + s • e') h ᵥ* rot (φ s)) l')
      ((queriesDot εq W W' e e' h x ᵥ* rot (φ 0)) l'
        + (queries εq (x ᵥ* W) e h ᵥ* rotDot (φ 0) ψ) l') 0 := by
    intro l'
    have h2 : ∀ l : RotChan R U, HasDerivAt (fun s : ℝ =>
        queries εq (x ᵥ* (W + s • W')) (e + s • e') h l * rot (φ s) l l')
        (queriesDot εq W W' e e' h x l * rot (φ 0) l l'
          + queries εq (x ᵥ* W) e h l * rotDot (φ 0) ψ l l') 0 := fun l => by
      have h3 := (hasDerivAt_queries (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x)
        hεq l).fun_mul (hasDerivAt_rot hφ l l')
      simpa only [zero_smul, add_zero] using h3
    have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h2 l
    rw [Finset.sum_add_distrib] at h3
    exact h3
  have h4 : ∀ l' : RotChan R U, HasDerivAt (fun s : ℝ =>
      (queries εq (x ᵥ* (W + s • W')) (e + s • e') h ᵥ* rot (φ s)) l'
        * keys εk (x₀ ᵥ* (W + s • W')) (e + s • e') h l')
      ((queriesDot εq W W' e e' h x ᵥ* rot (φ 0)) l' * keys εk (x₀ ᵥ* W) e h l'
        + (queries εq (x ᵥ* W) e h ᵥ* rotDot (φ 0) ψ) l' * keys εk (x₀ ᵥ* W) e h l'
        + (queries εq (x ᵥ* W) e h ᵥ* rot (φ 0)) l' * keysDot εk W W' e e' h x₀ l') 0 :=
      fun l' => by
    have h5 := (h1 l').fun_mul (hasDerivAt_keys (W := W) (W' := W') (e := e) (e' := e') (h := h)
      (x := x₀) hεk l')
    simp only [zero_smul, add_zero] at h5
    exact h5.congr_deriv (by ring)
  have h6 := HasDerivAt.fun_sum (u := Finset.univ) fun l' _ => h4 l'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h6
  exact h6

omit [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] in
/-- **The motion of the weight of the first token** if the arguments of `η` and `Δ` do not move. -/
theorem hasDerivAt_firstWeight (hεq : 0 < εq) (hεk : 0 < εk)
    (hm : ∀ x : d → ℝ, (x ᵥ* W') (.mix h) = 0)
    (hs : ∀ x : d → ℝ, (x ᵥ* W') (.step h) + e'.2.2.2.2.1 h = 0) :
    HasDerivAt (fun s : ℝ => firstWeight εq εk (x ᵥ* (W + s • W')) (x₀ ᵥ* (W + s • W'))
        (e + s • e') h)
      (forget (x ᵥ* W) e h * (mixing (x₀ ᵥ* W) h * stepSize (x₀ ᵥ* W) e h
          + (1 - mixing (x ᵥ* W) h) * stepSize (x ᵥ* W) e h)
        * (turnScoreDot εq εk W W' e e' h x x₀ (stepSize (x ᵥ* W) e h)
          - (1 - Real.exp (-softplus ((x ᵥ* W) (.decay h)))) * (x ᵥ* W') (.decay h)
            * stepSize (x ᵥ* W) e h * turnScore εq εk W e h x x₀ (stepSize (x ᵥ* W) e h))) 0 := by
  have hm' : ∀ x : d → ℝ, HasDerivAt (fun s : ℝ => mixing (x ᵥ* (W + s • W')) h) 0 0 := fun x => by
    have h1 := hasDerivAt_mixing (W := W) (W' := W') (h := h) (x := x)
    rwa [hm, mul_zero] at h1
  have hs' : ∀ x : d → ℝ,
      HasDerivAt (fun s : ℝ => stepSize (x ᵥ* (W + s • W')) (e + s • e') h) 0 0 := fun x => by
    have h1 := hasDerivAt_stepSize (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x)
    rwa [hs, mul_zero] at h1
  -- the forget gate
  have h1 : HasDerivAt (fun s : ℝ => forget (x ᵥ* (W + s • W')) (e + s • e') h)
      (forget (x ᵥ* W) e h * -((1 - Real.exp (-softplus ((x ᵥ* W) (.decay h))))
        * (x ᵥ* W') (.decay h) * stepSize (x ᵥ* W) e h)) 0 := by
    have h2 := (hasDerivAt_softplus _).comp (0 : ℝ)
      (hasDerivAt_vecMul_line (W := W) (W' := W') (x := x) (.decay h))
    have h3 := ((h2.fun_mul (hs' x)).fun_neg).exp
    simp only [Function.comp_apply, zero_smul, add_zero, mul_zero, sigmoid_eq_softplus] at h3
    exact h3
  -- the rotation
  have h4 : ∀ m, HasDerivAt (fun s : ℝ =>
      (stepSize (x ᵥ* (W + s • W')) (e + s • e') h • fun m => (x ᵥ* (W + s • W')) (.angle m)) m)
      ((stepSize (x ᵥ* W) e h • (x ᵥ* colθ W')) m) 0 := fun m => by
    have h5 := (hs' x).fun_mul (hasDerivAt_vecMul_line (W := W) (W' := W') (x := x) (.angle m))
    simp only [zero_smul, add_zero, zero_mul, zero_add] at h5
    exact h5
  have h5 := hasDerivAt_turn (W := W) (W' := W') (e := e) (e' := e') (h := h) (x := x) (x₀ := x₀)
    hεq hεk h4
  have h6 := (h1.fun_mul (((hm' x₀).fun_mul (hs' x₀)).fun_add
    (((hm' x).const_sub 1).fun_mul (hs' x)))).fun_mul h5
  simp only [zero_smul, add_zero, zero_mul, mul_zero, neg_zero] at h6
  refine h6.congr_deriv ?_
  show _ * -_ * _ * turnScore εq εk W e h x x₀ (stepSize (x ᵥ* W) e h)
    + _ * _ * turnScoreDot εq εk W W' e e' h x x₀ (stepSize (x ᵥ* W) e h) = _
  ring

end Mamba3Head

/-- **The motion of the outputs of the second token** if the arguments of `η` and `Δ` do not move.
-/
theorem dot_second (hK : (mamba3Core n H R U V εq εk).Analytic) (hεq : 0 < εq) (hεk : 0 < εk)
    (hn : 2 ≤ n) (W W' : Matrix d (Mamba3Col H R U V) ℝ) (e e' : Mamba3Params H R U)
    (v : Matrix (Fin n) d ℝ) (h : H) (j : V) (hm : ∀ x : d → ℝ, (x ᵥ* W') (.mix h) = 0)
    (hs : ∀ x : d → ℝ, (x ᵥ* W') (.step h) + e'.2.2.2.2.1 h = 0) {x x₀ : d → ℝ}
    (hx : v ⟨1, hn⟩ = x) (hx₀ : v ⟨0, zero_lt_two.trans_le hn⟩ = x₀) :
    (mamba3Core n H R U V εq εk).dot (W, e) v (W', e') ⟨1, hn⟩ (h, j)
      = forget (x ᵥ* W) e h * (mixing (x₀ ᵥ* W) h * stepSize (x₀ ᵥ* W) e h
          + (1 - mixing (x ᵥ* W) h) * stepSize (x ᵥ* W) e h)
        * (turnScoreDot εq εk W W' e e' h x x₀ (stepSize (x ᵥ* W) e h)
          - (1 - Real.exp (-softplus ((x ᵥ* W) (.decay h)))) * (x ᵥ* W') (.decay h)
            * stepSize (x ᵥ* W) e h * turnScore εq εk W e h x x₀ (stepSize (x ᵥ* W) e h))
          * (x₀ ᵥ* W) (.v h j)
        + firstWeight εq εk (x ᵥ* W) (x₀ ᵥ* W) e h * (x₀ ᵥ* W') (.v h j)
        + ((mixing (x ᵥ* W) h * stepSize (x ᵥ* W) e h * ownScoreDot εq εk W W' e e' h x
            + e'.2.2.2.2.2 h) * (x ᵥ* W) (.v h j)
          + ownWeight εq εk (x ᵥ* W) e h * (x ᵥ* W') (.v h j)) := by
  subst hx hx₀
  have h1 := hK.hasDerivAt_line (W, e) (W', e') v ⟨1, hn⟩ (h, j)
  have h2 := (hasDerivAt_firstWeight (W := W) (W' := W') (e := e) (e' := e') (h := h)
    (x := v ⟨1, hn⟩) (x₀ := v ⟨0, zero_lt_two.trans_le hn⟩) hεq hεk hm hs).fun_mul
      (hasDerivAt_vecMul_line (W := W) (W' := W') (x := v ⟨0, zero_lt_two.trans_le hn⟩) (.v h j))
  have h3 := (hasDerivAt_ownWeight (W := W) (W' := W') (e := e) (e' := e') (h := h)
    (x := v ⟨1, hn⟩) hεq hεk).fun_mul
      (hasDerivAt_vecMul_line (W := W) (W' := W') (x := v ⟨1, hn⟩) (.v h j))
  have h4 := h2.fun_add h3
  simp only [zero_smul, add_zero, hm, hs, mul_zero, zero_mul, zero_add] at h4
  exact h1.unique (h4.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => val_second hn (W + s • W', e + s • e') v h j))

end LinearHybrid
