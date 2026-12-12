import SkipsLean.Network.Attention
import SkipsLean.OneBlock.Tanh

/-!
# A sum of attention heads with scores that depend on the positions

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 4, Step 2, and Section 6 (the heads of all blocks of a residual
network with small writes form one block).

A family of heads `j ∈ J` is given by matrices: head `j` has the scores
`x_t B_j(t, s) x_s^⊤ + β_j(t, s)`, with one matrix `B_j(t, s)` and one number `β_j(t, s)` for
every pair of tokens, and the output `∑_j P_j(x) x C_j`, where row `t` of `P_j(x)` holds the
weights of the scores of token `t`. Under rotary embeddings `B_j(t, s) = E W_Q R^{t−s} W_K^⊤ E^⊤
/ √d_h`, and under an additive position bias `β_j(t, s)` is the bias.

"(a) Equal tokens. If all tokens equal `x`, every head gives every token `x C_i`, whatever the
scores, since the weights of a token sum to one."

"(b) One score. […] For rows `w, z ∈ ℝ^{d_in}` and `ε ≠ 0`, take the input `x^ε` with
`x_3 = ε w`, `x_s = z/ε`, all other tokens `0`. At token 3, head `i` has the score
`ε² w B_i^{(0)} w^⊤` for token 3 itself, `w B_i^{(m)} z^⊤` for token `s`, and `0` for the other
tokens. With `a_i^ε` its weight on token `s` and `ã_i^ε` its weight on token 3,
`ε y_3(x^ε) = ε² w M + ∑_i (a_i^ε z C_i + ε² ã_i^ε w C_i) =: Φ(ε, θ)`. The right side is
real-analytic in `(ε, θ)` on `ℝ × ℝ^P`, also at `ε = 0`, where
`Φ(0, θ) = G(w) := ∑_i z C_i / (1 + k e^{−w B_i^{(m)} z^⊤})`. For `ε ≠ 0`,
`D_θ Φ(ε, θ) η = ε D_θ y_3(x^ε) η = 0`. As `D_θ Φ` is continuous in `ε`, the derivative of `G`
along `η` vanishes, for all `w` and `z`. With `1/(1 + k e^{−q}) = ½ + ½ tanh(½ (q − log k))`,
`G(w) = ½ z S + ½ ∑_i tanh(½ (w B_i^{(m)} z^⊤ − log k)) z C_i`. For fixed `z` this is, as a
function of `w`, a network with one hidden layer of tanh units, one per head […]. Lemma B.3 for
tanh then gives `(D_θ B_i^{(m)} η) z^⊤ = 0` and `z (D_θ C_i η) = 0`. This holds for all `z` in an
open set".

Here these two steps for any finite family `J` of heads given by matrices, with no network, as
`OneBlock/AttentionFamily.lean` does for heads without positions: the heads may be those of one
block or of all blocks of a network. The matrices move along curves `M(τ)`, `B_j(t, s)(τ)`,
`C_j(τ)` that are differentiable at `τ = 0`; the biases are constants. With biases, the scores of
the tokens other than `s` in (b) tend to `β_j(t, s')`, so the paper's `k` becomes
`∑_{s' ≠ s} e^{β_j(t, s') − β_j(t, s)}`, the sum over the tokens `s' ≠ s` that `t` sees.

* `attnFamilyPos sees B β C x`: the output of the family at the input `x`.
* `attnFamilyPos_equal_tokens`: (a).
* `attnFamilyPos_rigid_sum`: if `x M(τ) + (the output of the family)` has derivative `0` at
  `τ = 0` at every input, then the derivative of `M + ∑_j C_j` at `0` vanishes.
* `attnFamilyPos_rigid_score`: (b). If moreover token `t` sees itself and another token `s`, and
  some `v` has the `B_j(t, s)(0) v^⊤` nonzero and pairwise non-collinear and every `v C_j(0)`
  nonzero, then the derivatives of every `B_j(t, s)` and of every `C_j` at `0` vanish.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T dIn dOut J : Type*} [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype J]
variable {sees : T → T → Prop} [DecidableRel sees]

/-- **The output of a family of heads with scores that depend on the positions:** head `j` has
the scores `x_t B_j(t, s) x_s^⊤ + β_j(t, s)` and the output `P_j(x) x C_j`. -/
noncomputable def attnFamilyPos (sees : T → T → Prop) [DecidableRel sees]
    (B : J → T → T → Matrix dIn dIn ℝ) (β : J → T → T → ℝ) (C : J → Matrix dIn dOut ℝ)
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  ∑ j, attnWeights sees (Matrix.of fun t s => x t ⬝ᵥ (B j t s *ᵥ x s) + β j t s) * x * C j


/-! ### Helpers: rows, weights and derivatives -/

/-- Helper: row `t` of a sum of matrices. -/
private theorem row_sum_fpos {ι m n : Type*} [Fintype ι] (F : ι → Matrix m n ℝ) (t : m) :
    (∑ i, F i) t = ∑ i, F i t := by
  ext o
  rw [Matrix.sum_apply, Finset.sum_apply]

/-- Helper: row `t` of a sum of two matrices. -/
private theorem row_add_fpos {m n : Type*} (A B : Matrix m n ℝ) (t : m) :
    (A + B) t = A t + B t :=
  rfl

/-- Helper: a vector `p` against a matrix whose rows all equal `u` gives `(∑_s p_s) u`. -/
private theorem vecMul_const_fpos {m n : Type*} [Fintype m] (p : m → ℝ) (u : n → ℝ) :
    p ᵥ* (Matrix.of fun _ : m => u) = (∑ s, p s) • u := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_smul]
  rfl

/-- Helper: the weights of a row that sees some token sum to `1`. -/
private theorem attnWeights_sum_fpos (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
    ∑ s, attnWeights sees Z t s = 1 := by
  obtain ⟨s₀, hs₀⟩ := ht
  -- the denominator is positive, since `t` sees `s₀`
  have hpos : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩
    · split_ifs <;> positivity
    · rw [ite_eq_left hs₀]
      exact Real.exp_pos _
  have hP : ∀ s, attnWeights sees Z t s
      = (if sees t s then Real.exp (Z t s) else 0)
        / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ => hP s, ← Finset.sum_div, div_self hpos.ne']

/-- Helper: `τ ↦ x N(τ)` has the derivative `x N'`. -/
private theorem hasDerivAt_vecMul_fpos {m n : Type*} [Fintype m] [Fintype n] (x : m → ℝ)
    {N : ℝ → Matrix m n ℝ} {N' : Matrix m n ℝ} (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => x ᵥ* N τ) (x ᵥ* N') 0 :=
  hasDerivAt_pi.2 fun b => HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN a) b).const_mul (x a)

/-- Helper: `τ ↦ N(τ) y` has the derivative `N' y`. -/
private theorem hasDerivAt_mulVec_fpos {m n : Type*} [Fintype m] [Fintype n] (y : n → ℝ)
    {N : ℝ → Matrix m n ℝ} {N' : Matrix m n ℝ} (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => N τ *ᵥ y) (N' *ᵥ y) 0 :=
  hasDerivAt_pi.2 fun a => HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN a) b).mul_const (y b)

/-- Helper: `τ ↦ x v(τ)^⊤` has the derivative `x v'^⊤`. -/
private theorem hasDerivAt_dot_fpos {n : Type*} [Fintype n] (x : n → ℝ) {v : ℝ → n → ℝ}
    {v' : n → ℝ} (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun τ => x ⬝ᵥ v τ) (x ⬝ᵥ v') 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 hv j).const_mul (x j)

/-- Helper: the derivative at `0` of `τ ↦ x M(τ) + γ(τ) + ∑_i tanh(x c_i(τ) + β_i) a_i(τ)`, in the
form of `UnitsRigid`. -/
private theorem hasDerivAt_units_fpos {n k q : Type*} [Fintype n] [Fintype k] [Fintype q]
    (x : n → ℝ) {Mf : ℝ → Matrix n k ℝ} {γf : ℝ → k → ℝ} {cf : q → ℝ → n → ℝ} (β : q → ℝ)
    {af : q → ℝ → k → ℝ} {M' : Matrix n k ℝ} {γ' : k → ℝ} {c' c0 : q → n → ℝ}
    {a' a0 : q → k → ℝ} (hM : HasDerivAt Mf M' 0) (hγ : HasDerivAt γf γ' 0)
    (hc : ∀ i, HasDerivAt (cf i) (c' i) 0) (ha : ∀ i, HasDerivAt (af i) (a' i) 0)
    (hc0 : ∀ i, cf i 0 = c0 i) (ha0 : ∀ i, af i 0 = a0 i) :
    HasDerivAt (fun τ => x ᵥ* Mf τ + γf τ + ∑ i, Real.tanh (x ⬝ᵥ cf i τ + β i) • af i τ)
      (x ᵥ* M' + γ' + ∑ i, (Real.tanh (x ⬝ᵥ c0 i + β i) • a' i
        + ((1 - Real.tanh (x ⬝ᵥ c0 i + β i) ^ 2) * (x ⬝ᵥ c' i + 0)) • a0 i)) 0 := by
  -- the chain rule through `tanh` for every unit
  have hth : ∀ i, HasDerivAt (fun τ => Real.tanh (x ⬝ᵥ cf i τ + β i))
      ((1 - Real.tanh (x ⬝ᵥ c0 i + β i) ^ 2) * (x ⬝ᵥ c' i + 0)) 0 := by
    intro i
    have hdot : HasDerivAt (fun τ => x ⬝ᵥ cf i τ + β i) (x ⬝ᵥ c' i + 0) 0 :=
      (hasDerivAt_dot_fpos x (hc i)).add (hasDerivAt_const (0 : ℝ) (β i))
    exact (hasDerivAt_tanh _).comp_of_eq (0 : ℝ) hdot (by simp only [hc0])
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hth i).smul (ha i)
  exact (((hasDerivAt_vecMul_fpos x hM).add hγ).add hsum).congr_deriv (by simp only [hc0, ha0])

/-- Helper: a matrix `N` with `N v = 0` for all `v` near `v₀` is `0`. -/
private theorem eq_zero_of_mulVec_fpos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : (n → ℝ) → Prop} {v₀ : n → ℝ} (hP : ∀ᶠ v in nhds v₀, P v) (N : Matrix m n ℝ)
    (h : ∀ v, P v → N *ᵥ v = 0) : N = 0 := by
  -- the kernel of `v ↦ N v` has nonempty interior, so it is everything
  have hK : LinearMap.ker (Matrix.mulVecLin N) = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨v₀, ?_⟩
    exact interior_mono (fun v hv => LinearMap.mem_ker.2 (h v hv))
      (mem_interior_iff_mem_nhds.2 hP)
  ext a b
  have h1 : Pi.single b 1 ∈ LinearMap.ker (Matrix.mulVecLin N) := hK ▸ Submodule.mem_top
  have h2 := congrFun (LinearMap.mem_ker.1 h1) a
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h2
  exact h2

/-- Helper: a matrix `N` with `v N = 0` for all `v` near `v₀` is `0`. -/
private theorem eq_zero_of_vecMul_fpos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P : (m → ℝ) → Prop} {v₀ : m → ℝ} (hP : ∀ᶠ v in nhds v₀, P v) (N : Matrix m n ℝ)
    (h : ∀ v, P v → v ᵥ* N = 0) : N = 0 :=
  Matrix.transpose_eq_zero.1 (eq_zero_of_mulVec_fpos hP Nᵀ fun v hv => by
    rw [Matrix.mulVec_transpose]
    exact h v hv)

omit [Fintype dOut] in
/-- **(a) Equal tokens:** if token `t` sees some token and all tokens equal `u`, the output of
the family at `t` is `u ∑_j C_j`, whatever the scores. -/
theorem attnFamilyPos_equal_tokens (t : T) (ht : ∃ s, sees t s)
    (B : J → T → T → Matrix dIn dIn ℝ) (β : J → T → T → ℝ) (C : J → Matrix dIn dOut ℝ)
    (u : dIn → ℝ) :
    attnFamilyPos sees B β C (Matrix.of fun _ => u) t = u ᵥ* ∑ j, C j := by
  -- head `j` gives `(∑_s P_j(x)_{ts}) u C_j = u C_j`
  rw [attnFamilyPos, row_sum_fpos, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, vecMul_const_fpos,
    attnWeights_sum_fpos _ t ht, one_smul]

/-- **A flat direction keeps `M + ∑_j C_j`:** let token `t` see some token. If, along curves
`M(τ)`, `B_j(t, s)(τ)`, `C_j(τ)` of matrices, the output `x M(τ) + ∑_j P_j(x) x C_j(τ)` has
derivative `0` at `τ = 0` at every input `x`, then `M'(0) + ∑_j C_j'(0) = 0`. -/
theorem attnFamilyPos_rigid_sum (t : T) (ht : ∃ s, sees t s) (Mc : ℝ → Matrix dIn dOut ℝ)
    (Bc : J → T → T → ℝ → Matrix dIn dIn ℝ) (β : J → T → T → ℝ)
    (Cc : J → ℝ → Matrix dIn dOut ℝ) (dM : Matrix dIn dOut ℝ) (dC : J → Matrix dIn dOut ℝ)
    (hM : HasDerivAt Mc dM 0) (hC : ∀ j, HasDerivAt (Cc j) (dC j) 0)
    (hflat : ∀ x : Matrix T dIn ℝ, HasDerivAt
      (fun τ : ℝ => x * Mc τ
        + attnFamilyPos sees (fun j t' s' => Bc j t' s' τ) β (fun j => Cc j τ) x) 0 0) :
    dM + ∑ j, dC j = 0 := by
  classical
  -- at the input whose rows all equal `u`, row `t` of the output is `u (M(τ) + ∑_j C_j(τ))`
  have hzero : ∀ u : dIn → ℝ, u ᵥ* (dM + ∑ j, dC j) = 0 := by
    intro u
    have hN : HasDerivAt (fun τ => Mc τ + ∑ j, Cc j τ) (dM + ∑ j, dC j) 0 :=
      hM.add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hC j)
    have h1 := hasDerivAt_vecMul_fpos u hN
    have h2 := hasDerivAt_pi.1 (hflat (Matrix.of fun _ => u)) t
    refine (h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))).trans
      rfl
    dsimp only
    rw [row_add_fpos, Matrix.mul_apply_eq_vecMul, attnFamilyPos_equal_tokens t ht,
      Matrix.vecMul_add]
    rfl
  -- a matrix that kills every row is `0`
  exact eq_zero_of_vecMul_fpos (P := fun _ => True) (v₀ := 0)
    (Filter.Eventually.of_forall fun _ => trivial) _ fun u _ => hzero u

/-! ### Helpers for (b): the row of token `t` at the input `x^ε` -/

/-- Helper: the input `x^ε` of (b): the row `ε w` at `t`, the row `ε⁻¹ z` at `s`, `0` at every
other token. -/
private noncomputable def epsInput_fpos [DecidableEq T] (t s : T) (w z : dIn → ℝ) (ε : ℝ) :
    Matrix T dIn ℝ :=
  Matrix.of fun t' => if t' = t then ε • w else if t' = s then ε⁻¹ • z else 0

/-- Helper: **the function `F`** with `ε y_t(x^ε) = F(ε², P)`: for the data
`p = (e, q, r, zc, wc, wm)` it is `e wm + ∑_i (a_i zc_i + e ã_i wc_i)` with the weights
`a_i = e^{q_i + bs_i} / den_i`, `ã_i = e^{e r_i + bt_i} / den_i`,
`den_i = e^{q_i + bs_i} + e^{e r_i + bt_i} + c_i`. -/
private noncomputable def rowF_fpos {ι k : Type*} [Fintype ι] (bs bt c : ι → ℝ)
    (p : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → k → ℝ) × (ι → k → ℝ) × (k → ℝ)) : k → ℝ :=
  p.1 • p.2.2.2.2.2 + ∑ i, ((Real.exp (p.2.1 i + bs i)
      / (Real.exp (p.2.1 i + bs i) + Real.exp (p.1 * p.2.2.1 i + bt i) + c i)) • p.2.2.2.1 i
    + (p.1 * (Real.exp (p.1 * p.2.2.1 i + bt i)
      / (Real.exp (p.2.1 i + bs i) + Real.exp (p.1 * p.2.2.1 i + bt i) + c i))) • p.2.2.2.2.1 i)

/-- Helper: `F` is smooth in all its arguments, `e` included, since `c ≥ 0` keeps the
denominators positive. -/
private theorem contDiff_rowF_fpos {ι k : Type*} [Fintype ι] [Fintype k] (bs bt c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : ContDiff ℝ 1 (rowF_fpos (k := k) bs bt c) := by
  have hne : ∀ i, ∀ p : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → k → ℝ) × (ι → k → ℝ) × (k → ℝ),
      Real.exp (p.2.1 i + bs i) + Real.exp (p.1 * p.2.2.1 i + bt i) + c i ≠ 0 := by
    intro i p
    have := hc i
    positivity
  unfold rowF_fpos
  fun_prop (disch := exact hne _)

/-- Helper: `e^{q + b_s} / (e^{q + b_s} + e^{b_t} + c) = ½ + ½ tanh(½ (q - log κ))` with
`κ = (e^{b_t} + c) / e^{b_s}`, for `c ≥ 0`. -/
private theorem weight_tanh_fpos (q bs bt c : ℝ) (hc : 0 ≤ c) :
    Real.exp (q + bs) / (Real.exp (q + bs) + Real.exp bt + c)
      = 1 / 2 + 1 / 2 * Real.tanh (1 / 2 * (q - Real.log ((Real.exp bt + c) / Real.exp bs))) := by
  have hk : 0 < (Real.exp bt + c) / Real.exp bs := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / 2 * (q - Real.log ((Real.exp bt + c) / Real.exp bs)) := ⟨_, rfl⟩
  rw [← hy]
  have hq : q = y + y + Real.log ((Real.exp bt + c) / Real.exp bs) := by rw [hy]; ring
  have he : Real.exp (q + bs) = Real.exp y * Real.exp y * (Real.exp bt + c) := by
    rw [hq, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hk]
    field_simp
  rw [he, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h1 := Real.exp_pos y
  have h2 : 0 < Real.exp bt + c := by positivity
  field_simp
  ring

/-- Helper: **`F` at `e = 0`** is `½ ∑_i zc_i + ∑_i tanh(½ (q_i - log κ_i)) ½ zc_i`, with
`κ_i = (e^{bt_i} + c_i) / e^{bs_i}`. -/
private theorem rowF_zero_fpos {ι k : Type*} [Fintype ι] (bs bt c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (q r : ι → ℝ) (zc wc : ι → k → ℝ) (wm : k → ℝ) :
    rowF_fpos bs bt c ((0 : ℝ) ^ 2, q, r, zc, wc, wm)
      = (1 / 2 : ℝ) • ∑ i, zc i + ∑ i, Real.tanh (1 / 2 * (q i
          - Real.log ((Real.exp (bt i) + c i) / Real.exp (bs i)))) • ((1 / 2 : ℝ) • zc i) := by
  simp only [rowF_fpos, sq, mul_zero, zero_mul, zero_add, zero_smul, add_zero]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_tanh_fpos _ _ _ _ (hc i), add_smul, smul_smul, mul_comm (1 / 2 : ℝ)]

/-- Helper: `ε ((A ε⁻¹ z + B ε w) C) = A z C + ε² B w C` for `ε ≠ 0`. -/
private theorem smul_row_fpos {n k : Type*} [Fintype n] (ε A B : ℝ) (hε : ε ≠ 0) (w z : n → ℝ)
    (C : Matrix n k ℝ) :
    ε • ((A • (ε⁻¹ • z) + B • (ε • w)) ᵥ* C) = A • (z ᵥ* C) + (ε ^ 2 * B) • (w ᵥ* C) := by
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    Matrix.smul_vecMul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  · field_simp
  · ring

/-- Helper: a continuous function of `ε` that vanishes for `ε ≠ 0` vanishes at `0`. -/
private theorem eq_zero_of_continuous_fpos {F : Type*} [TopologicalSpace F] [T2Space F]
    [Zero F] {D : ℝ → F} (hD : Continuous D) (h : ∀ ε : ℝ, ε ≠ 0 → D ε = 0) : D 0 = 0 := by
  have hcl : IsClosed {ε : ℝ | D ε = 0} := isClosed_eq hD continuous_const
  have hsub : ({0}ᶜ : Set ℝ) ⊆ {ε | D ε = 0} := fun ε hε => h ε hε
  have h1 := hcl.closure_subset_iff.2 hsub
  rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at h1
  exact h1 (Set.mem_univ 0)

/-- Helper: row `t` of the weights against a matrix `X` whose rows vanish outside `s` and `t`,
when `t` sees `t` and `s`: the weights of `s` and `t`, with the scores `g s'` at the other
tokens. -/
private theorem weights_vecMul_fpos [DecidableEq T] {n : Type*} (t s : T) (hst : s ≠ t)
    (htt : sees t t) (hts : sees t s) (Z : Matrix T T ℝ) (X : Matrix T n ℝ)
    (hX : ∀ s', s' ≠ s → s' ≠ t → X s' = 0) (g : T → ℝ)
    (hZ : ∀ s', s' ≠ s → s' ≠ t → Z t s' = g s') :
    attnWeights sees Z t ᵥ* X
      = (Real.exp (Z t s) / (Real.exp (Z t s) + Real.exp (Z t t)
          + ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t),
            Real.exp (g s'))) • X s
        + (Real.exp (Z t t) / (Real.exp (Z t s) + Real.exp (Z t t)
          + ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t),
            Real.exp (g s'))) • X t := by
  -- the denominator: the tokens `s`, `t` and the others
  have hden : (∑ s', if sees t s' then Real.exp (Z t s') else 0)
      = Real.exp (Z t s) + Real.exp (Z t t)
        + ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t),
          Real.exp (g s') := by
    have hs : ∀ s', (if sees t s' then Real.exp (Z t s') else 0)
        = (if s' = s then Real.exp (Z t s) else 0) + (if s' = t then Real.exp (Z t t) else 0)
          + (if sees t s' ∧ s' ≠ s ∧ s' ≠ t then Real.exp (g s') else 0) := by
      intro s'
      by_cases h1 : s' = s
      · subst h1
        simp [hts, hst]
      · by_cases h2 : s' = t
        · subst h2
          simp [htt, h1]
        · by_cases h3 : sees t s' <;> simp [h1, h2, h3, hZ s' h1 h2]
    rw [Finset.sum_congr rfl fun s' _ => hs s', Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_filter,
      ite_eq_left (Finset.mem_univ s), ite_eq_left (Finset.mem_univ t)]
  have hP : ∀ s', attnWeights sees Z t s'
      = (if sees t s' then Real.exp (Z t s') else 0)
        / ∑ s'', if sees t s'' then Real.exp (Z t s'') else 0 := by
    intro s'
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  -- only the rows `s` and `t` of `X` count
  rw [Matrix.vecMul_eq_sum,
    Fintype.sum_eq_add s t hst (fun s' h => by rw [hX s' h.1 h.2, smul_zero]), hP, hP,
    ite_eq_left hts, ite_eq_left htt, hden]

/-- Helper: `ε` times row `t` of one head at an input with the rows `ε w` at `t`, `ε⁻¹ z` at `s`
and `0` elsewhere: the scores are `w B(t,s) z^⊤ + b(t,s)` at `s`, `ε² w B(t,t) w^⊤ + b(t,t)` at
`t` and `b(t,s')` elsewhere. -/
private theorem head_row_fpos [DecidableEq T] {k : Type*} (t s : T) (hst : s ≠ t)
    (htt : sees t t) (hts : sees t s) (X : Matrix T dIn ℝ) (w z : dIn → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (hXt : X t = ε • w) (hXs : X s = ε⁻¹ • z) (hX0 : ∀ s', s' ≠ s → s' ≠ t → X s' = 0)
    (Bm : T → T → Matrix dIn dIn ℝ) (bj : T → T → ℝ) (Cm : Matrix dIn k ℝ) (c : ℝ)
    (hc : c = ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t),
      Real.exp (bj t s')) :
    ε • (attnWeights sees (Matrix.of fun t' s' => X t' ⬝ᵥ (Bm t' s' *ᵥ X s') + bj t' s')
        * X * Cm) t
      = (Real.exp (w ⬝ᵥ (Bm t s *ᵥ z) + bj t s) / (Real.exp (w ⬝ᵥ (Bm t s *ᵥ z) + bj t s)
          + Real.exp (ε ^ 2 * (w ⬝ᵥ (Bm t t *ᵥ w)) + bj t t) + c)) • (z ᵥ* Cm)
        + (ε ^ 2 * (Real.exp (ε ^ 2 * (w ⬝ᵥ (Bm t t *ᵥ w)) + bj t t)
          / (Real.exp (w ⬝ᵥ (Bm t s *ᵥ z) + bj t s)
            + Real.exp (ε ^ 2 * (w ⬝ᵥ (Bm t t *ᵥ w)) + bj t t) + c))) • (w ᵥ* Cm) := by
  -- the scores of row `t`
  have hZs : (Matrix.of fun t' s' => X t' ⬝ᵥ (Bm t' s' *ᵥ X s') + bj t' s') t s
      = w ⬝ᵥ (Bm t s *ᵥ z) + bj t s := by
    rw [Matrix.of_apply, hXt, hXs, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_smul, inv_mul_cancel₀ hε, one_smul]
  have hZt : (Matrix.of fun t' s' => X t' ⬝ᵥ (Bm t' s' *ᵥ X s') + bj t' s') t t
      = ε ^ 2 * (w ⬝ᵥ (Bm t t *ᵥ w)) + bj t t := by
    rw [Matrix.of_apply, hXt, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul,
      smul_eq_mul, sq]
  have hZo : ∀ s', s' ≠ s → s' ≠ t
      → (Matrix.of fun t' s' => X t' ⬝ᵥ (Bm t' s' *ᵥ X s') + bj t' s') t s' = bj t s' :=
    fun s' h1 h2 => by
      rw [Matrix.of_apply, hX0 s' h1 h2, Matrix.mulVec_zero, dotProduct_zero, zero_add]
  rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
    weights_vecMul_fpos t s hst htt hts _ X hX0 _ hZo, hZs, hZt, ← hc, hXs, hXt]
  exact smul_row_fpos ε _ _ hε w z Cm

omit [Fintype dOut] in
/-- Helper: **`ε y_t(x^ε) = F(ε², P)`** for `ε ≠ 0`, where `P` collects `q_j = w B_j(t,s) z^⊤`,
`r_j = w B_j(t,t) w^⊤`, `z C_j`, `w C_j` and `w M`. -/
private theorem row_eps_fpos [DecidableEq T] (t s : T) (hst : s ≠ t) (htt : sees t t)
    (hts : sees t s) (M : Matrix dIn dOut ℝ) (B : J → T → T → Matrix dIn dIn ℝ)
    (β : J → T → T → ℝ) (C : J → Matrix dIn dOut ℝ) (c : J → ℝ)
    (hc : ∀ j, c j = ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t),
      Real.exp (β j t s'))
    (w z : dIn → ℝ) (ε : ℝ) (hε : ε ≠ 0) :
    ε • (epsInput_fpos t s w z ε * M + attnFamilyPos sees B β C (epsInput_fpos t s w z ε)) t
      = rowF_fpos (fun j => β j t s) (fun j => β j t t) c
          (ε ^ 2, fun j => w ⬝ᵥ (B j t s *ᵥ z), fun j => w ⬝ᵥ (B j t t *ᵥ w),
            fun j => z ᵥ* C j, fun j => w ᵥ* C j, w ᵥ* M) := by
  obtain ⟨X, hX⟩ : ∃ X, X = epsInput_fpos (dIn := dIn) t s w z ε := ⟨_, rfl⟩
  rw [← hX]
  have hXt : X t = ε • w := by
    rw [hX]
    exact ite_eq_left rfl
  have hXs : X s = ε⁻¹ • z := by
    rw [hX]
    exact (ite_eq_right hst).trans (ite_eq_left rfl)
  have hX0 : ∀ s', s' ≠ s → s' ≠ t → X s' = 0 := fun s' h1 h2 => by
    rw [hX]
    exact (ite_eq_right h2).trans (ite_eq_right h1)
  simp only [rowF_fpos]
  rw [row_add_fpos, attnFamilyPos, row_sum_fpos, smul_add, Finset.smul_sum]
  congr 1
  · -- the term `x_t M = ε w M`
    rw [Matrix.mul_apply_eq_vecMul, hXt, Matrix.smul_vecMul, smul_smul, sq]
  · -- head by head
    refine Finset.sum_congr rfl fun j _ => ?_
    exact head_row_fpos t s hst htt hts X w z ε hε hXt hXs hX0 (B j) (β j) (C j) (c j) (hc j)

/-- **(b) One score:** let token `t` see itself and another token `s`. Let the curves `M(τ)`,
`B_j(t, s)(τ)`, `B_j(t, t)(τ)` and `C_j(τ)` be differentiable at `τ = 0`, and let some `v` have
the columns `B_j(t, s)(0) v^⊤` nonzero and pairwise non-collinear and every row `v C_j(0)`
nonzero. If the output `x M(τ) + ∑_j P_j(x) x C_j(τ)` has derivative `0` at `τ = 0` at every
input `x`, then the derivatives of every `B_j(t, s)` and of every `C_j` at `0` vanish. -/
theorem attnFamilyPos_rigid_score [DecidableEq T] (t s : T) (hst : s ≠ t) (htt : sees t t)
    (hts : sees t s) (Mc : ℝ → Matrix dIn dOut ℝ) (Bc : J → T → T → ℝ → Matrix dIn dIn ℝ)
    (β : J → T → T → ℝ) (Cc : J → ℝ → Matrix dIn dOut ℝ) (dB : J → Matrix dIn dIn ℝ)
    (dC : J → Matrix dIn dOut ℝ) (hM : DifferentiableAt ℝ Mc 0)
    (hB : ∀ j, HasDerivAt (Bc j t s) (dB j) 0) (hBtt : ∀ j, DifferentiableAt ℝ (Bc j t t) 0)
    (hC : ∀ j, HasDerivAt (Cc j) (dC j) 0)
    (hv : ∃ v : dIn → ℝ, (∀ j, Bc j t s 0 *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, Bc i t s 0 *ᵥ v ≠ r • (Bc j t s 0 *ᵥ v))
      ∧ (∀ j, v ᵥ* Cc j 0 ≠ 0))
    (hflat : ∀ x : Matrix T dIn ℝ, HasDerivAt
      (fun τ : ℝ => x * Mc τ
        + attnFamilyPos sees (fun j t' s' => Bc j t' s' τ) β (fun j => Cc j τ) x) 0 0) :
    ∀ j, dB j = 0 ∧ dC j = 0 := by
  classical
  -- the constants of row `t`: `c_j = ∑_{s' ∉ {s, t}, t sees s'} e^{β_j(t, s')}`, `log κ_j`
  obtain ⟨c, hc⟩ : ∃ c : J → ℝ, ∀ j, c j
      = ∑ s' ∈ Finset.univ.filter (fun s' => sees t s' ∧ s' ≠ s ∧ s' ≠ t), Real.exp (β j t s') :=
    ⟨_, fun j => rfl⟩
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    rw [hc j]
    positivity
  obtain ⟨lk, hlk⟩ : ∃ lk : J → ℝ,
      ∀ j, lk j = Real.log ((Real.exp (β j t t) + c j) / Real.exp (β j t s)) := ⟨_, fun j => rfl⟩
  -- `F`, smooth in all its arguments
  obtain ⟨F, hFdef⟩ : ∃ F, F = rowF_fpos (k := dOut) (fun j => β j t s) (fun j => β j t t) c :=
    ⟨_, rfl⟩
  have hF : ContDiff ℝ 1 F := by
    rw [hFdef]
    exact contDiff_rowF_fpos _ _ c hc0
  -- for all rows `w`, `z`: the derivative of the tanh network in `w` vanishes
  have hzero : ∀ w z : dIn → ℝ,
      w ᵥ* (0 : Matrix dIn dOut ℝ) + (1 / 2 : ℝ) • (z ᵥ* ∑ j, dC j)
        + ∑ j, (Real.tanh (w ⬝ᵥ ((1 / 2 : ℝ) • (Bc j t s 0 *ᵥ z)) + -(1 / 2) * lk j)
            • ((1 / 2 : ℝ) • (z ᵥ* dC j))
          + ((1 - Real.tanh (w ⬝ᵥ ((1 / 2 : ℝ) • (Bc j t s 0 *ᵥ z)) + -(1 / 2) * lk j) ^ 2)
              * (w ⬝ᵥ ((1 / 2 : ℝ) • (dB j *ᵥ z)) + 0))
            • ((1 / 2 : ℝ) • (z ᵥ* Cc j 0))) = 0 := by
    intro w z
    -- the data `P(τ)` of row `t` along the curves, differentiable at `0`
    obtain ⟨P, hPdef⟩ : ∃ P : ℝ → (J → ℝ) × (J → ℝ) × (J → dOut → ℝ) × (J → dOut → ℝ)
        × (dOut → ℝ), ∀ τ, P τ = (fun j => w ⬝ᵥ (Bc j t s τ *ᵥ z),
          fun j => w ⬝ᵥ (Bc j t t τ *ᵥ w), fun j => z ᵥ* Cc j τ, fun j => w ᵥ* Cc j τ,
          w ᵥ* Mc τ) := ⟨_, fun τ => rfl⟩
    obtain ⟨P', hP⟩ : ∃ P', HasDerivAt P P' 0 := by
      have hPfun : P = fun τ => (fun j => w ⬝ᵥ (Bc j t s τ *ᵥ z),
          fun j => w ⬝ᵥ (Bc j t t τ *ᵥ w), fun j => z ᵥ* Cc j τ, fun j => w ᵥ* Cc j τ,
          w ᵥ* Mc τ) := funext hPdef
      rw [hPfun]
      exact ⟨_, (hasDerivAt_pi.2 fun j =>
          hasDerivAt_dot_fpos w (hasDerivAt_mulVec_fpos z (hB j))).prodMk
        ((hasDerivAt_pi.2 fun j => hasDerivAt_dot_fpos w
            (hasDerivAt_mulVec_fpos w (hBtt j).hasDerivAt)).prodMk
          ((hasDerivAt_pi.2 fun j => hasDerivAt_vecMul_fpos z (hC j)).prodMk
            ((hasDerivAt_pi.2 fun j => hasDerivAt_vecMul_fpos w (hC j)).prodMk
              (hasDerivAt_vecMul_fpos w hM.hasDerivAt))))⟩
    -- the τ-derivative `D(ε)` of `F(ε², P(τ))` at `0`, by the chain rule
    have hchain : ∀ ε : ℝ, HasDerivAt (fun τ => F (ε ^ 2, P τ))
        (fderiv ℝ F (ε ^ 2, P 0) (0, P')) 0 := by
      intro ε
      have hγ : HasDerivAt (fun τ : ℝ => (ε ^ 2, P τ)) ((0 : ℝ), P') 0 :=
        (hasDerivAt_const (0 : ℝ) (ε ^ 2)).prodMk hP
      exact ((hF.differentiable one_ne_zero) (ε ^ 2, P 0)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hγ rfl
    -- `D(ε) = 0` for `ε ≠ 0`: there `F(ε², P(τ)) = ε y_t(x^ε)`, whose derivative is `0`
    have hDε : ∀ ε : ℝ, ε ≠ 0 → fderiv ℝ F (ε ^ 2, P 0) (0, P') = 0 := by
      intro ε hε
      have h2 := (hasDerivAt_pi.1 (hflat (epsInput_fpos t s w z ε)) t).const_smul ε
      have h3 := (hchain ε).unique (h2.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => ?_))
      · exact h3.trans (smul_zero ε)
      · dsimp only
        rw [hFdef, hPdef τ]
        exact (row_eps_fpos t s hst htt hts (Mc τ) (fun j t' s' => Bc j t' s' τ) β
          (fun j => Cc j τ) c hc w z ε hε).symm
    -- `D` is continuous in `ε`, so `D(0) = 0`
    have hD : Continuous fun ε : ℝ => fderiv ℝ F (ε ^ 2, P 0) (0, P') :=
      ((hF.continuous_fderiv one_ne_zero).comp
        ((continuous_pow 2).prodMk continuous_const)).clm_apply continuous_const
    have hD0 := eq_zero_of_continuous_fpos hD hDε
    -- at `ε = 0`, `F(0, P(τ))` is the tanh network in `w`
    have hG := hasDerivAt_units_fpos w (Mf := fun _ => (0 : Matrix dIn dOut ℝ))
      (γf := fun τ => (1 / 2 : ℝ) • (z ᵥ* ∑ j, Cc j τ))
      (cf := fun j τ => (1 / 2 : ℝ) • (Bc j t s τ *ᵥ z)) (fun j => -(1 / 2) * lk j)
      (af := fun j τ => (1 / 2 : ℝ) • (z ᵥ* Cc j τ))
      (c0 := fun j => (1 / 2 : ℝ) • (Bc j t s 0 *ᵥ z))
      (a0 := fun j => (1 / 2 : ℝ) • (z ᵥ* Cc j 0))
      (hasDerivAt_const (0 : ℝ) (0 : Matrix dIn dOut ℝ))
      ((hasDerivAt_vecMul_fpos z (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        hC j)).const_smul (1 / 2 : ℝ))
      (fun j => (hasDerivAt_mulVec_fpos z (hB j)).const_smul (1 / 2 : ℝ))
      (fun j => (hasDerivAt_vecMul_fpos z (hC j)).const_smul (1 / 2 : ℝ))
      (fun j => rfl) (fun j => rfl)
    refine hG.unique (((hchain 0).congr_deriv hD0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => ?_))
    dsimp only
    rw [hFdef, hPdef τ, rowF_zero_fpos _ _ _ hc0, Matrix.vecMul_zero, zero_add,
      Matrix.vecMul_sum]
    refine congrArg ((1 / 2 : ℝ) • ∑ i, z ᵥ* Cc i τ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have harg : w ⬝ᵥ ((1 / 2 : ℝ) • (Bc j t s τ *ᵥ z)) + -(1 / 2) * lk j
        = 1 / 2 * (w ⬝ᵥ (Bc j t s τ *ᵥ z)
          - Real.log ((Real.exp (β j t t) + c j) / Real.exp (β j t s))) := by
      rw [hlk j, dotProduct_smul, smul_eq_mul]
      ring
    rw [harg]
  -- Lemma B.3 for tanh, at every `z` with the three properties
  have hstep : ∀ z : dIn → ℝ, (∀ j, Bc j t s 0 *ᵥ z ≠ 0)
      → (∀ i j, i ≠ j → ∀ r : ℝ, Bc i t s 0 *ᵥ z ≠ r • (Bc j t s 0 *ᵥ z))
      → (∀ j, z ᵥ* Cc j 0 ≠ 0)
      → (∀ j, dB j *ᵥ z = 0) ∧ (∀ j, z ᵥ* dC j = 0) := by
    intro z h1 h2 h3
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    obtain ⟨-, -, hψc, -, hψa⟩ := tanh_unitsRigid dIn dOut J
      (fun j => (1 / 2 : ℝ) • (Bc j t s 0 *ᵥ z)) (fun j => -(1 / 2) * lk j)
      (fun j => (1 / 2 : ℝ) • (z ᵥ* Cc j 0)) 0
      ((1 / 2 : ℝ) • (z ᵥ* ∑ j, dC j)) (fun j => (1 / 2 : ℝ) • (dB j *ᵥ z)) 0
      (fun j => (1 / 2 : ℝ) • (z ᵥ* dC j))
      (fun j => smul_ne_zero hhalf (h3 j)) (fun j => smul_ne_zero hhalf (h1 j))
      (fun i j hij r hr => h2 i j hij r (by
        rw [smul_comm r] at hr
        exact smul_right_injective _ hhalf hr))
      (fun x => hzero x z)
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have h := congrFun hψc j
      simpa [hhalf] using h
    · have h := congrFun hψa j
      simpa [hhalf] using h
  -- the `z` with the three properties form a neighbourhood of the given `v`
  obtain ⟨v₀, hv1, hv2, hv3⟩ := hv
  have hBc : ∀ j, Continuous fun v : dIn → ℝ => Bc j t s 0 *ᵥ v :=
    fun j => continuous_const.matrix_mulVec continuous_id
  have hCc : ∀ j, Continuous fun v : dIn → ℝ => v ᵥ* Cc j 0 :=
    fun j => continuous_id.matrix_vecMul continuous_const
  have hnhds : ∀ᶠ v in nhds v₀, (∀ j, Bc j t s 0 *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, Bc i t s 0 *ᵥ v ≠ r • (Bc j t s 0 *ᵥ v))
      ∧ (∀ j, v ᵥ* Cc j 0 ≠ 0) := by
    refine (Filter.eventually_all.2 fun j => (hBc j).continuousAt.eventually_ne (hv1 j)).and
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_).and
        (Filter.eventually_all.2 fun j => (hCc j).continuousAt.eventually_ne (hv3 j)))
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · -- non-collinearity of a pair is linear independence, an open condition
      have hli : LinearIndependent ℝ ![Bc i t s 0 *ᵥ v₀, Bc j t s 0 *ᵥ v₀] := by
        rw [linearIndependent_fin2]
        exact ⟨hv1 j, fun r h => hv2 i j hij r h.symm⟩
      have hcont : Continuous fun v : dIn → ℝ => ![Bc i t s 0 *ᵥ v, Bc j t s 0 *ᵥ v] :=
        continuous_pi (Fin.forall_fin_two.2 ⟨hBc i, hBc j⟩)
      refine ((hcont.tendsto v₀).eventually hli.eventually).mono fun v hv _ r h => ?_
      rw [linearIndependent_fin2] at hv
      exact hv.2 r h.symm
  -- a matrix that kills every `v` of a neighbourhood is `0`
  intro j
  exact ⟨eq_zero_of_mulVec_fpos hnhds _ fun v hv => (hstep v hv.1 hv.2.1 hv.2.2).1 j,
    eq_zero_of_vecMul_fpos hnhds _ fun v hv => (hstep v hv.1 hv.2.1 hv.2.2).2 j⟩

end Skips
