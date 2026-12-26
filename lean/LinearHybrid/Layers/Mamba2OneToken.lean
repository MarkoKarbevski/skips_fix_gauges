import LinearHybrid.Layers.DeltaOneToken

/-!
# One token of the memory of Mamba-2

The key lemma for Lemma 7 of the paper, for Mamba-2: if only the token `t` has written, a head has
the outputs `o_j = (Δ (q kᵀ) + δ) u_j` with `q = SiLU(z^Q)`, `k = SiLU(z^K)`, `u = SiLU(z^V)` and
`Δ = softplus(z^Δ)`.

The arguments of one head are numbered by `OneHead.Slot`, as for the delta rule. Its last element,
`Slot.b`, stands here for the argument `z^Δ` of `Δ`.

* `tokenOut`: the outputs `o_j`.
* `tokenEq`: the equation `ȯ_j = ϑ_j o_j`, with numbers `ς` in the place of the sigmoids and of `Δ`.
  It is polynomial in the arguments and in their motions, and analytic in `ς`.
* `tokenEq_eq_zero`: it follows from `ȯ_j = ϑ_j o_j`.
* `oneToken_rigid`: if it holds for all inputs, then `ϑ = 0` and neither `δ` nor an argument moves.
-/

namespace LinearHybrid.Mamba2Head

open Matrix OneHead

variable {K V : Type} [Fintype K]

/-! ### The function softplus -/

/-- Softplus is positive. -/
theorem softplus_pos (z : ℝ) : 0 < softplus z :=
  Real.log_pos (by linarith [Real.exp_pos z])

/-- **The derivative of softplus,** `σ(z) = 1 - e^{-softplus(z)}`, as a function of its value. -/
theorem hasDerivAt_softplus (z : ℝ) : HasDerivAt softplus (1 - Real.exp (-softplus z)) z := by
  have h1 : 0 < 1 + Real.exp z := by positivity
  have h2 := ((Real.hasDerivAt_exp z).const_add 1).log h1.ne'
  refine h2.congr_deriv ?_
  rw [softplus, Real.exp_neg, Real.exp_log h1]
  field_simp
  ring

/-! ### The motion of one token -/

/-- **The outputs of a head if only the last token has written,** `(Δ (q kᵀ) + δ) u_j`. -/
noncomputable def tokenOut (δ : ℝ) (z : Slot K V → ℝ) (j : V) : ℝ :=
  (softplus (z .b) * (∑ l, Skips.silu (z (.q l)) * Skips.silu (z (.k l))) + δ)
    * Skips.silu (z (.v j))

/-- The output of a token is positive if `δ` and the arguments of the channels are positive. -/
theorem tokenOut_pos {δ : ℝ} (hδ : 0 < δ) {z : Slot K V → ℝ} (hz : ∀ i, i ≠ .b → 0 < z i) (j : V) :
    0 < tokenOut δ z j := by
  refine mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (softplus_pos _).le
    (Finset.sum_nonneg fun l _ => mul_nonneg ?_ ?_)) hδ) (silu_pos (hz _ (by simp)))
  · exact (silu_pos (hz _ (by simp))).le
  · exact (silu_pos (hz _ (by simp))).le

/-- The kind of the number that belongs to an argument: a softplus for `Δ`, and sigmoids for the
channels. -/
def kind : Slot K V → NumKind
  | .b => .softplus
  | _ => .sigmoid

/-- **The numbers** that belong to the arguments `z`. -/
noncomputable def num (z : Slot K V → ℝ) (i : Slot K V) : ℝ := (kind i).fn (z i)

/-- The product `X Yᵀ` of the query and the key. -/
def prodQK (z ς : Slot K V → ℝ) : ℝ := ∑ l, slotVal z ς (.q l) * slotVal z ς (.k l)

/-- The motion of `prodQK`. -/
def prodQKDot (z z' ς : Slot K V → ℝ) : ℝ :=
  ∑ l, (slotDot z z' ς (.q l) * slotVal z ς (.k l) + slotVal z ς (.q l) * slotDot z z' ς (.k l))

/-- **The equation `ȯ_j = ϑ_j o_j` for one token,** the left side minus the right side, where the
number `δ` moves by `δ'`. The number `ς .b` stands for `Δ`, whose motion is `(1 - e^{-Δ}) ż^Δ`. -/
noncomputable def tokenEq (δ δ' : ℝ) (ϑ : V → ℝ) (z z' ς : Slot K V → ℝ) (j : V) : ℝ :=
  ((1 - Real.exp (-ς .b)) * z' .b * prodQK z ς + ς .b * prodQKDot z z' ς + δ') * slotVal z ς (.v j)
    + (ς .b * prodQK z ς + δ) * slotDot z z' ς (.v j)
    - ϑ j * ((ς .b * prodQK z ς + δ) * slotVal z ς (.v j))

omit [Fintype K] in
/-- The motion of `SiLU(z)` for the channels. -/
private theorem hasDerivAt_silu_slot {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0) {i : Slot K V}
    (hi : num (a 0) i = Real.sigmoid (a 0 i)) :
    HasDerivAt (fun s => Skips.silu (a s i)) (slotDot (a 0) a' (num (a 0)) i) 0 := by
  have h1 := (Real.hasDerivAt_sigmoid (a 0 i)).comp (0 : ℝ) (ha i)
  refine ((ha i).fun_mul h1).congr_deriv ?_
  simp only [slotDot, Function.comp_apply, hi]
  ring

/-- **The equation `ȯ_j = ϑ_j o_j` for one token** gives the equation `tokenEq`, with the values of
the functions as the numbers `ς`. -/
theorem tokenEq_eq_zero {δ : ℝ → ℝ} {δ' : ℝ} (hδ : HasDerivAt δ δ' 0) {ϑ : V → ℝ}
    {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ} (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0)
    {j : V} (hD : HasDerivAt (fun s => tokenOut (δ s) (a s) j) (ϑ j * tokenOut (δ 0) (a 0) j) 0) :
    tokenEq (δ 0) δ' ϑ (a 0) a' (num (a 0)) j = 0 := by
  have h1 := (hasDerivAt_softplus (a 0 .b)).comp (0 : ℝ) (ha .b)
  have h2 : HasDerivAt (fun s => ∑ l, Skips.silu (a s (.q l)) * Skips.silu (a s (.k l))) _ 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_silu_slot ha (i := .q l) rfl).fun_mul
      (hasDerivAt_silu_slot ha (i := .k l) rfl)
  have h3 := (((h1.fun_mul h2).fun_add hδ).fun_mul
    (hasDerivAt_silu_slot ha (i := .v j) rfl)).unique hD
  have h4 : ∀ i, i ≠ .b → Skips.silu (a 0 i) = slotVal (a 0) (num (a 0)) i := fun i hi => by
    cases i <;> first | rfl | exact absurd rfl hi
  have h5 : prodQK (a 0) (num (a 0)) = ∑ l, Skips.silu (a 0 (.q l)) * Skips.silu (a 0 (.k l)) := rfl
  have h6 : prodQKDot (a 0) a' (num (a 0)) = ∑ l, (slotDot (a 0) a' (num (a 0)) (.q l)
      * Skips.silu (a 0 (.k l)) + Skips.silu (a 0 (.q l)) * slotDot (a 0) a' (num (a 0)) (.k l)) :=
    rfl
  have h7 : num (a 0) .b = softplus (a 0 .b) := rfl
  rw [tokenEq, h5, h6, h7, ← h4 _ (by simp)]
  rw [tokenOut] at h3
  simp only [Function.comp_apply] at h3
  linear_combination h3

/-! ### At most a pole along a line -/

/-- `F(x + μ⁻¹ y, ς)` times a power of `μ` is analytic in `(μ, ς)`, also at `μ = 0`. -/
private def PoleOn {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] (y : X)
    (F : X → (ι → ℝ) → ℝ) : Prop :=
  ∀ x, ∃ (N : ℕ) (G : ℝ × (ι → ℝ) → ℝ), AnalyticOnNhd ℝ G Set.univ ∧
    ∀ μ : ℝ, μ ≠ 0 → ∀ ς, G (μ, ς) = μ ^ N • F (x + μ⁻¹ • y) ς

namespace PoleOn

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] {y : X}
  {F F' : X → (ι → ℝ) → ℝ}

/-- Affine functions of the input. -/
private theorem affine {f : X → ℝ} {r : ℝ} (hf : ∀ x (t : ℝ), f (x + t • y) = f x + t * r) :
    PoleOn y fun (x : X) (_ : ι → ℝ) => f x := fun x =>
  ⟨1, fun p => p.1 * f x + r, (analyticOnNhd_fst.mul analyticOnNhd_const).add analyticOnNhd_const,
    fun μ hμ ς => by
      dsimp only
      rw [hf, pow_one, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]⟩

/-- Analytic functions of the numbers `ς`. -/
private theorem number {f : (ι → ℝ) → ℝ} (hf : ∀ ς, AnalyticAt ℝ f ς) :
    PoleOn y fun (_ : X) (ς : ι → ℝ) => f ς := fun _ =>
  ⟨0, fun p => f p.2, fun p _ => (hf p.2).comp_of_eq analyticAt_snd rfl,
    fun μ _ ς => by rw [pow_zero, one_smul]⟩

/-- Constants. -/
private theorem const (a : ℝ) : PoleOn y fun (_ : X) (_ : ι → ℝ) => a :=
  number fun _ => analyticAt_const

/-- The numbers `ς_i`. -/
private theorem coord (i : ι) : PoleOn y fun (_ : X) (ς : ι → ℝ) => ς i :=
  number fun ς => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt ς

/-- Products. -/
private theorem mul (h : PoleOn y F) (h' : PoleOn y F') : PoleOn y fun x ς => F x ς * F' x ς := by
  intro x
  obtain ⟨N, G, hG, h⟩ := h x
  obtain ⟨N', G', hG', h'⟩ := h' x
  refine ⟨N + N', fun p => G p * G' p, hG.mul hG', fun μ hμ ς => ?_⟩
  dsimp only
  rw [h μ hμ, h' μ hμ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Sums. -/
private theorem add (h : PoleOn y F) (h' : PoleOn y F') : PoleOn y fun x ς => F x ς + F' x ς := by
  intro x
  obtain ⟨N, G, hG, h⟩ := h x
  obtain ⟨N', G', hG', h'⟩ := h' x
  refine ⟨N + N', fun p => p.1 ^ N' * G p + p.1 ^ N * G' p,
    ((analyticOnNhd_fst.pow N').mul hG).add ((analyticOnNhd_fst.pow N).mul hG'), fun μ hμ ς => ?_⟩
  dsimp only
  rw [h μ hμ, h' μ hμ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Differences. -/
private theorem sub (h : PoleOn y F) (h' : PoleOn y F') : PoleOn y fun x ς => F x ς - F' x ς := by
  have h1 := h.add ((const (-1)).mul h')
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h1

/-- Finite sums. -/
private theorem sum {κ : Type*} (s : Finset κ) {F : κ → X → (ι → ℝ) → ℝ}
    (h : ∀ i, PoleOn y (F i)) : PoleOn y fun x ς => ∑ i ∈ s, F i x ς := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : ℝ)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end PoleOn

/-- The equation of one token has at most a pole along a line of inputs. -/
private theorem poleOn_tokenEq [Fintype V] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq K] [DecidableEq V] (δ δ' : ℝ) (ϑ : V → ℝ) {z z' : Slot K V → X → ℝ} {y : X}
    {r r' : Slot K V → ℝ} (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hz' : ∀ i x (t : ℝ), z' i (x + t • y) = z' i x + t * r' i) (j : V) :
    PoleOn y fun x ς => tokenEq δ δ' ϑ (fun i => z i x) (fun i => z' i x) ς j := by
  have h1 : ∀ i, PoleOn y fun x ς => slotVal (fun i => z i x) ς i := fun i =>
    (PoleOn.affine (hz i)).mul (.coord i)
  have h2 : ∀ i, PoleOn y fun x ς => slotDot (fun i => z i x) (fun i => z' i x) ς i := fun i =>
    (PoleOn.affine (hz' i)).mul ((PoleOn.coord i).add (((PoleOn.affine (hz i)).mul (.coord i)).mul
      ((PoleOn.const 1).sub (.coord i))))
  have h3 : PoleOn y fun x ς => prodQK (fun i => z i x) ς := .sum _ fun l => (h1 _).mul (h1 _)
  have h4 : PoleOn y fun x ς => prodQKDot (fun i => z i x) (fun i => z' i x) ς :=
    .sum _ fun l => ((h2 _).mul (h1 _)).add ((h1 _).mul (h2 _))
  -- the factor `1 - e^{-Δ}`
  have h5 : PoleOn y fun (_ : X) (ς : Slot K V → ℝ) => 1 - Real.exp (-ς .b) := .number fun ς =>
    analyticAt_const.fun_sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot K V => ℝ)
      .b).analyticAt ς).fun_neg.rexp'
  have h6 : PoleOn y fun x ς => ς .b * prodQK (fun i => z i x) ς + δ :=
    ((PoleOn.coord Slot.b).mul h3).add (.const δ)
  exact (((((h5.mul (.affine (hz' .b))).mul h3).add ((PoleOn.coord Slot.b).mul h4)).add
    (.const δ')).mul (h1 _)).add (h6.mul (h2 _)) |>.sub ((PoleOn.const (ϑ j)).mul (h6.mul (h1 _)))

/-! ### The coefficients -/

/-- The equation of one token if only one channel of the queries, of the keys and of the values is
not zero: every motion vanishes, and so does `ϑ`. -/
private theorem eq_zero_of_coefficients {a k m a' k' m' g' δ δ' ϑ : ℝ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hm : m ≠ 0) (hδ : δ ≠ 0)
    (h : ∀ p q w D : ℝ, ((1 - Real.exp (-D)) * g' * ((a * p) * (k * q))
        + D * ((a' * (p + a * p * (1 - p))) * (k * q) + (a * p) * (k' * (q + k * q * (1 - q))))
        + δ') * (m * w) + (D * ((a * p) * (k * q)) + δ) * (m' * (w + m * w * (1 - w)))
      - ϑ * ((D * ((a * p) * (k * q)) + δ) * (m * w)) = 0) :
    ϑ = 0 ∧ δ' = 0 ∧ g' = 0 ∧ m' = 0 ∧ a' = 0 ∧ k' = 0 := by
  -- without the query: the coefficient of `ω²`
  have h1 := h 0 0 1 0
  have h2 := h 0 0 2 0
  have hm' : m' = 0 := by
    have h3 : (δ * m) * m' = 0 := by linear_combination h1 - (1 / 2) * h2
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hδ hm)
  subst hm'
  have hδ' : δ' = ϑ * δ := by
    have h3 : m * (δ' - ϑ * δ) = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hm)
  subst hδ'
  -- divide by `u_j`, and compare `Δ = 1` and `Δ = 2`
  have hE : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE1 : 1 - Real.exp (-1) ≠ 0 :=
    (sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0))).ne'
  have hg : g' = 0 := by
    have h3 := h 1 1 1 1
    have h4 := h 1 1 1 2
    rw [hE] at h4
    have h5 : ((1 - Real.exp (-1)) ^ 2 * (a * k * m)) * g' = 0 := by
      linear_combination 2 * h3 - h4
    exact (mul_eq_zero.1 h5).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hE1) (mul_ne_zero (mul_ne_zero ha hk) hm))
  subst hg
  -- the coefficients of `ξ² η` and of `ξ η²`
  have h6 := h 1 1 1 1
  have ha' : a' = 0 := by
    have h7 : (a * k * m) * a' = 0 := by linear_combination h6 - (1 / 2) * h 2 1 1 1
    exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero (mul_ne_zero ha hk) hm)
  have hk' : k' = 0 := by
    have h7 : (a * k * m) * k' = 0 := by linear_combination h6 - (1 / 2) * h 1 2 1 1
    exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero (mul_ne_zero ha hk) hm)
  subst ha' hk'
  have hϑ : ϑ = 0 := by
    have h7 : (a * k * m) * ϑ = 0 := by linear_combination -h6
    exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero (mul_ne_zero ha hk) hm)
  exact ⟨hϑ, by rw [hϑ, zero_mul], rfl, rfl, rfl, rfl⟩

/-- Positive slopes: three affine functions of `t` are positive for large `t`. -/
private theorem exists_pos_line {z₁ z₂ z₃ r₁ r₂ r₃ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃) :
    ∃ T : ℝ, ∀ t, T ≤ t → 0 < z₁ + t * r₁ ∧ 0 < z₂ + t * r₂ ∧ 0 < z₃ + t * r₃ := by
  have key : ∀ {z r : ℝ}, 0 < r → ∀ {t : ℝ}, |z| / r + 1 ≤ t → 0 < z + t * r := by
    intro z r hr t ht
    have h1 : (|z| / r + 1) * r ≤ t * r := mul_le_mul_of_nonneg_right ht hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne'] at h1
    linarith [neg_abs_le z]
  refine ⟨max (|z₁| / r₁ + 1) (max (|z₂| / r₂ + 1) (|z₃| / r₃ + 1)), fun t ht => ?_⟩
  exact ⟨key h₁ ((le_max_left _ _).trans ht), key h₂ (((le_max_left _ _).trans
    (le_max_right _ _)).trans ht), key h₃ (((le_max_right _ _).trans (le_max_right _ _)).trans ht)⟩

/-- **One token of the memory of Mamba-2:** let the arguments change by `t r_i` when the input
changes by `t y`, where `r_i` is positive for the channels and negative for `Δ`, and the numbers
`|r_i|` are linearly independent over `ℚ`. Let their motions be affine along this line. If the
equation `ȯ_j = ϑ_j o_j` for one token holds for all inputs, then `ϑ = 0`, and neither `δ` nor an
argument moves. -/
theorem oneToken_rigid [Fintype V] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty K]
    [Nonempty V] {δ δ' : ℝ} (hδ : δ ≠ 0) {ϑ : V → ℝ} {z z' : Slot K V → X → ℝ} {y : X}
    {r r' : Slot K V → ℝ} (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hz' : ∀ i x (t : ℝ), z' i (x + t • y) = z' i x + t * r' i) (hr0 : ∀ i, i ≠ .b → 0 < r i)
    (hrb : r .b < 0) (hr : LinearIndependent ℚ fun i => |r i|)
    (h : ∀ x j, tokenEq δ δ' ϑ (fun i => z i x) (fun i => z' i x) (num fun i => z i x) j = 0) :
    ϑ = 0 ∧ δ' = 0 ∧ ∀ i x, z' i x = 0 := by
  classical
  -- the numbers `ς` are independent of the input
  have hfree : ∀ x ς j, tokenEq δ δ' ϑ (fun i => z i x) (fun i => z' i x) ς j = 0 := by
    intro x ς j
    refine eq_zero_of_freeNumbers_line kind z y r hz (fun i => ?_) (fun i hi => ?_) hr
      (fun x ς => tokenEq δ δ' ϑ (fun i => z i x) (fun i => z' i x) ς j)
      (poleOn_tokenEq δ δ' ϑ hz hz' j) (fun x => h x j) x ς
    · by_cases hi : i = .b
      · rw [hi]
        exact hrb.ne
      · exact (hr0 i hi).ne'
    · cases i <;> first | exact hrb | cases hi
  -- inputs at which the arguments of one channel of each kind are not zero
  have key : ∀ x l j, z (.q l) x ≠ 0 → z (.k l) x ≠ 0 → z (.v j) x ≠ 0 →
      ϑ j = 0 ∧ δ' = 0 ∧ z' .b x = 0 ∧ z' (.v j) x = 0 ∧ z' (.q l) x = 0 ∧ z' (.k l) x = 0 := by
    intro x l j h1 h2 h3
    refine eq_zero_of_coefficients h1 h2 h3 hδ fun p q w D => ?_
    have h4 := hfree x (fun
      | .q i => if i = l then p else 0
      | .k i => if i = l then q else 0
      | .v i => if i = j then w else 0
      | .b => D) j
    simpa [tokenEq, prodQK, prodQKDot, slotVal, slotDot, Finset.sum_add_distrib] using h4
  have hr1 : ∀ l j, 0 < r (.q l) ∧ 0 < r (.k l) ∧ 0 < r (.v j) := fun l j =>
    ⟨hr0 _ (by simp), hr0 _ (by simp), hr0 _ (by simp)⟩
  -- all other inputs lie on a line through such inputs
  have line : ∀ i l j, (∀ x, z (.q l) x ≠ 0 → z (.k l) x ≠ 0 → z (.v j) x ≠ 0 → z' i x = 0) →
      ∀ x, z' i x = 0 := by
    intro i l j hi x
    obtain ⟨T, hT⟩ := exists_pos_line (z₁ := z (.q l) x) (z₂ := z (.k l) x) (z₃ := z (.v j) x)
      (hr1 l j).1 (hr1 l j).2.1 (hr1 l j).2.2
    have h0 : ∀ t, T ≤ t → z' i x + t * r' i = 0 := fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hT t ht
      rw [← hz']
      exact hi _ (by rw [hz]; exact h1.ne') (by rw [hz]; exact h2.ne') (by rw [hz]; exact h3.ne')
    have h1 := h0 T le_rfl
    have h2 := h0 (T + 1) (by linarith)
    have h3 : r' i = 0 := by linear_combination h2 - h1
    rwa [h3, mul_zero, add_zero] at h1
  obtain ⟨l₀⟩ := ‹Nonempty K›
  obtain ⟨j₀⟩ := ‹Nonempty V›
  have h0 : ∀ j, ϑ j = 0 ∧ δ' = 0 := by
    intro j
    obtain ⟨T, hT⟩ := exists_pos_line (z₁ := z (.q l₀) 0) (z₂ := z (.k l₀) 0) (z₃ := z (.v j) 0)
      (hr1 l₀ j).1 (hr1 l₀ j).2.1 (hr1 l₀ j).2.2
    obtain ⟨h1, h2, h3⟩ := hT T le_rfl
    have h4 := key (0 + T • y) l₀ j (by rw [hz]; exact h1.ne') (by rw [hz]; exact h2.ne')
      (by rw [hz]; exact h3.ne')
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨funext fun j => (h0 j).1, (h0 j₀).2, fun i => ?_⟩
  cases i with
  | q l => exact line _ l j₀ fun x h1 h2 h3 => (key x l j₀ h1 h2 h3).2.2.2.2.1
  | k l => exact line _ l j₀ fun x h1 h2 h3 => (key x l j₀ h1 h2 h3).2.2.2.2.2
  | v j => exact line _ l₀ j fun x h1 h2 h3 => (key x l₀ j h1 h2 h3).2.2.2.1
  | b => exact line _ l₀ j₀ fun x h1 h2 h3 => (key x l₀ j₀ h1 h2 h3).2.2.1

end LinearHybrid.Mamba2Head
