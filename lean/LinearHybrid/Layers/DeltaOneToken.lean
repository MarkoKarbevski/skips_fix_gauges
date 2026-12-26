import LinearHybrid.General.FreeNumbers
import SkipsLean.Imports

/-!
# One token of the memory of the delta rule

The key lemma for Lemma 7 of the paper, for Gated DeltaNet and Kimi Delta Attention: if only the
token `t` has written, a head has the outputs `o_j = β (q kᵀ) u_j` with `q = ν(SiLU(z^Q))`,
`k = ν(SiLU(z^K))`, `u = SiLU(z^V)` and `β = σ(z^β)`.

* `Slot`: the arguments `z` of one head: those of the queries, keys and values, and that of `β`.
* `tokenEq`: the equation (9) for `o`, multiplied by powers of the norms, with numbers `ς` in the
  place of the sigmoids. It is polynomial in the arguments, in their motions and in `ς`.
* `tokenEq_eq_zero`: it follows from equation (9).
* `oneToken_rigid`: if it holds for all inputs, then `ϑ = 0` and no argument moves.
-/

namespace LinearHybrid.OneHead

open Matrix

/-- **The arguments of the functions of one head at one token:** those of the queries, the keys and
the values, and the argument of the write gate `β`. -/
inductive Slot (K V : Type)
  | q (l : K)
  | k (l : K)
  | v (j : V)
  | b
  deriving DecidableEq, Fintype

variable {K V : Type} [Fintype K] [Fintype V]

/-- `SiLU(z)`, with the number `ς` in the place of `σ(z)`. -/
def slotVal (z ς : Slot K V → ℝ) (i : Slot K V) : ℝ := z i * ς i

/-- The motion of `SiLU(z)` if `z` moves by `z'`, with the number `ς` in the place of `σ(z)`. -/
def slotDot (z z' ς : Slot K V → ℝ) (i : Slot K V) : ℝ :=
  z' i * (ς i + z i * ς i * (1 - ς i))

/-- The output `β (X Yᵀ) u_j` without the two norms. -/
def tokenNum (z ς : Slot K V → ℝ) (j : V) : ℝ :=
  ς .b * (∑ l, slotVal z ς (.q l) * slotVal z ς (.k l)) * slotVal z ς (.v j)

/-- The motion of `tokenNum`. -/
def tokenNumDot (z z' ς : Slot K V → ℝ) (j : V) : ℝ :=
  z' .b * (ς .b * (1 - ς .b)) * (∑ l, slotVal z ς (.q l) * slotVal z ς (.k l)) * slotVal z ς (.v j)
    + ς .b * (∑ l, (slotDot z z' ς (.q l) * slotVal z ς (.k l)
        + slotVal z ς (.q l) * slotDot z z' ς (.k l))) * slotVal z ς (.v j)
    + ς .b * (∑ l, slotVal z ς (.q l) * slotVal z ς (.k l)) * slotDot z z' ς (.v j)

/-- The square of a norm, `‖X‖² + ε`, for the channels `a l`. -/
def sqNorm (ε : ℝ) (a : K → Slot K V) (z ς : Slot K V → ℝ) : ℝ :=
  ∑ l, slotVal z ς (a l) * slotVal z ς (a l) + ε

/-- The motion of `sqNorm`. -/
def sqNormDot (a : K → Slot K V) (z z' ς : Slot K V → ℝ) : ℝ :=
  ∑ l, (slotDot z z' ς (a l) * slotVal z ς (a l) + slotVal z ς (a l) * slotDot z z' ς (a l))

/-- **Equation (9) for one token,** multiplied by `2 (R S)^{3/2}` with `R = ‖X‖² + εq` and
`S = ‖Y‖² + εk`: the left side minus the right side. -/
def tokenEq (εq εk c : ℝ) (ϑ : V → ℝ) (z z' ς : Slot K V → ℝ) (j : V) : ℝ :=
  2 * (sqNorm εq .q z ς * sqNorm εk .k z ς) * tokenNumDot z z' ς j
    - tokenNum z ς j * (sqNormDot .q z z' ς * sqNorm εk .k z ς
        + sqNorm εq .q z ς * sqNormDot .k z z' ς)
    - (2 * (sqNorm εq .q z ς * sqNorm εk .k z ς) * ϑ j * tokenNum z ς j
        + 2 * c * (∑ i, ϑ i * tokenNum z ς i ^ 2) * tokenNum z ς j)

/-! ### The motion of one token -/

/-- `SiLU(z) = z σ(z)`. -/
theorem silu_eq (z : ℝ) : Skips.silu z = z * Real.sigmoid z := rfl

/-- SiLU is positive at positive numbers. -/
theorem silu_pos {z : ℝ} (hz : 0 < z) : 0 < Skips.silu z :=
  mul_pos hz (Real.sigmoid_pos z)

omit [Fintype V] in
/-- The entries of `ν(x)` are positive multiples of those of `x`. -/
theorem unitRow_apply {ε : ℝ} (hε : 0 < ε) (x : K → ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ l, unitRow ε x l = m * x l :=
  ⟨(Real.sqrt (x ⬝ᵥ x + ε))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hε)), fun _ => rfl⟩

/-- **The outputs of a head if only the last token has written,** `β (ν(X) ν(Y)ᵀ) u_j`. -/
noncomputable def tokenOut (εq εk : ℝ) (z : Slot K V → ℝ) (j : V) : ℝ :=
  Real.sigmoid (z .b) * ((unitRow εq fun l => Skips.silu (z (.q l)))
    ⬝ᵥ (unitRow εk fun l => Skips.silu (z (.k l)))) * Skips.silu (z (.v j))

omit [Fintype V] in
/-- The output of a token is positive if all arguments are positive. -/
theorem tokenOut_pos [Nonempty K] {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {z : Slot K V → ℝ}
    (hz : ∀ i, 0 < z i) (j : V) : 0 < tokenOut εq εk z j := by
  obtain ⟨m, hm, h1⟩ := unitRow_apply hεq fun l => Skips.silu (z (.q l))
  obtain ⟨m', hm', h2⟩ := unitRow_apply hεk fun l => Skips.silu (z (.k l))
  refine mul_pos (mul_pos (Real.sigmoid_pos _) (Finset.sum_pos (fun l _ => ?_)
    Finset.univ_nonempty)) (silu_pos (hz _))
  rw [h1, h2]
  exact mul_pos (mul_pos hm (silu_pos (hz _))) (mul_pos hm' (silu_pos (hz _)))

omit [Fintype V] in
/-- The output is `tokenNum` divided by the two norms. -/
private theorem tokenOut_eq (εq εk : ℝ) (z : Slot K V → ℝ) (j : V) :
    tokenOut εq εk z j = (Real.sqrt (sqNorm εq .q z fun i => Real.sigmoid (z i)))⁻¹
      * (Real.sqrt (sqNorm εk .k z fun i => Real.sigmoid (z i)))⁻¹
      * tokenNum z (fun i => Real.sigmoid (z i)) j := by
  simp only [tokenOut, unitRow, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [sqNorm, tokenNum, slotVal, silu_eq, dotProduct]
  ring

omit [Fintype K] [Fintype V] in
/-- The motion of `SiLU(z)`. -/
private theorem hasDerivAt_slotVal {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0) (i : Slot K V) :
    HasDerivAt (fun s => slotVal (a s) (fun i => Real.sigmoid (a s i)) i)
      (slotDot (a 0) a' (fun i => Real.sigmoid (a 0 i)) i) 0 := by
  have h1 := (Real.hasDerivAt_sigmoid (a 0 i)).comp (0 : ℝ) (ha i)
  refine ((ha i).fun_mul h1).congr_deriv ?_
  simp only [slotDot, Function.comp_apply]
  ring

omit [Fintype V] in
/-- The motion of the square of a norm. -/
private theorem hasDerivAt_sqNorm {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0) (ε : ℝ) (f : K → Slot K V) :
    HasDerivAt (fun s => sqNorm ε f (a s) fun i => Real.sigmoid (a s i))
      (sqNormDot f (a 0) a' fun i => Real.sigmoid (a 0 i)) 0 :=
  (HasDerivAt.fun_sum fun l _ =>
    (hasDerivAt_slotVal ha (f l)).fun_mul (hasDerivAt_slotVal ha (f l))).add_const ε

omit [Fintype V] in
/-- The motion of the output without the norms. -/
private theorem hasDerivAt_tokenNum {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0) (j : V) :
    HasDerivAt (fun s => tokenNum (a s) (fun i => Real.sigmoid (a s i)) j)
      (tokenNumDot (a 0) a' (fun i => Real.sigmoid (a 0 i)) j) 0 := by
  have h1 := (Real.hasDerivAt_sigmoid (a 0 .b)).comp (0 : ℝ) (ha .b)
  have h2 : HasDerivAt (fun s => ∑ l, slotVal (a s) (fun i => Real.sigmoid (a s i)) (.q l)
      * slotVal (a s) (fun i => Real.sigmoid (a s i)) (.k l)) _ 0 := HasDerivAt.fun_sum fun l _ =>
    (hasDerivAt_slotVal ha (.q l)).fun_mul (hasDerivAt_slotVal ha (.k l))
  refine ((h1.fun_mul h2).fun_mul (hasDerivAt_slotVal ha (.v j))).congr_deriv ?_
  simp only [tokenNumDot, Function.comp_apply]
  ring

omit [Fintype V] in
/-- The square of a norm is positive. -/
private theorem sqNorm_pos {ε : ℝ} (hε : 0 < ε) (f : K → Slot K V) (z ς : Slot K V → ℝ) :
    0 < sqNorm ε f z ς :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hε

/-- **Equation (9) for one token** gives the polynomial equation `tokenEq`, with the values of the
sigmoids as the numbers `ς`. -/
theorem tokenEq_eq_zero {εq εk c : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {ϑ : V → ℝ}
    {a : ℝ → Slot K V → ℝ} {a' : Slot K V → ℝ} (ha : ∀ i, HasDerivAt (fun s => a s i) (a' i) 0)
    {D : V → ℝ} (hD : ∀ j, HasDerivAt (fun s => tokenOut εq εk (a s) j) (D j) 0)
    (hE : ∀ j, D j = (ϑ j + c * ∑ i, ϑ i * tokenOut εq εk (a 0) i ^ 2) * tokenOut εq εk (a 0) j)
    (j : V) : tokenEq εq εk c ϑ (a 0) a' (fun i => Real.sigmoid (a 0 i)) j = 0 := by
  -- the two norms `A` and `B` and their motions
  have hR := sqNorm_pos hεq .q (a 0) fun i => Real.sigmoid (a 0 i)
  have hS := sqNorm_pos hεk .k (a 0) fun i => Real.sigmoid (a 0 i)
  have h1 := (hasDerivAt_sqNorm ha εq .q).sqrt hR.ne'
  have h2 := (hasDerivAt_sqNorm ha εk .k).sqrt hS.ne'
  -- the output without the norms is the output times the norms
  have h3 : ∀ s, tokenNum (a s) (fun i => Real.sigmoid (a s i)) j
      = tokenOut εq εk (a s) j * (Real.sqrt (sqNorm εq .q (a s) fun i => Real.sigmoid (a s i))
        * Real.sqrt (sqNorm εk .k (a s) fun i => Real.sigmoid (a s i))) := by
    intro s
    have h4 := (Real.sqrt_pos.2 (sqNorm_pos hεq .q (a s) fun i => Real.sigmoid (a s i))).ne'
    have h5 := (Real.sqrt_pos.2 (sqNorm_pos hεk .k (a s) fun i => Real.sigmoid (a s i))).ne'
    rw [tokenOut_eq]
    field_simp
  have h4 := (hasDerivAt_tokenNum ha j).unique
    (((hD j).fun_mul (h1.fun_mul h2)).congr_of_eventuallyEq (.of_forall h3))
  -- insert the equation for the motion of the output
  have h5 : ∀ i, tokenOut εq εk (a 0) i ^ 2
      * (sqNorm εq .q (a 0) (fun i => Real.sigmoid (a 0 i))
        * sqNorm εk .k (a 0) fun i => Real.sigmoid (a 0 i))
      = tokenNum (a 0) (fun i => Real.sigmoid (a 0 i)) i ^ 2 := by
    intro i
    rw [tokenOut_eq, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hS.le]
    field_simp
  have h6 : (∑ i, ϑ i * tokenOut εq εk (a 0) i ^ 2)
      * (sqNorm εq .q (a 0) (fun i => Real.sigmoid (a 0 i))
        * sqNorm εk .k (a 0) fun i => Real.sigmoid (a 0 i))
      = ∑ i, ϑ i * tokenNum (a 0) (fun i => Real.sigmoid (a 0 i)) i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, h5]
  have hA := Real.sq_sqrt hR.le
  have hB := Real.sq_sqrt hS.le
  have hA0 := (Real.sqrt_pos.2 hR).ne'
  have hB0 := (Real.sqrt_pos.2 hS).ne'
  rw [tokenEq, h4, ← h6, h3 0, hE j]
  generalize Real.sqrt (sqNorm εq .q (a 0) fun i => Real.sigmoid (a 0 i)) = A at *
  generalize Real.sqrt (sqNorm εk .k (a 0) fun i => Real.sigmoid (a 0 i)) = B at *
  rw [← hA, ← hB]
  field_simp
  ring

/-! ### At most a pole along a line -/

/-- `F(x + μ⁻¹ y, ς)` times a power of `μ` is analytic in `(μ, ς)`, also at `μ = 0`. -/
private def PoleOn {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] (y : X)
    (F : X → (ι → ℝ) → ℝ) : Prop :=
  ∀ x, ∃ (N : ℕ) (G : ℝ × (ι → ℝ) → ℝ), AnalyticOnNhd ℝ G Set.univ ∧
    ∀ μ : ℝ, μ ≠ 0 → ∀ ς, G (μ, ς) = μ ^ N • F (x + μ⁻¹ • y) ς

namespace PoleOn

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] {y : X}
  {F F' : X → (ι → ℝ) → ℝ}

/-- Constants. -/
private theorem const (a : ℝ) : PoleOn y fun (_ : X) (_ : ι → ℝ) => a := fun _ =>
  ⟨0, fun _ => a, analyticOnNhd_const, fun μ _ ς => by rw [pow_zero, one_smul]⟩

/-- Affine functions of the input. -/
private theorem affine {f : X → ℝ} {r : ℝ} (hf : ∀ x (t : ℝ), f (x + t • y) = f x + t * r) :
    PoleOn y fun (x : X) (_ : ι → ℝ) => f x := fun x =>
  ⟨1, fun p => p.1 * f x + r, (analyticOnNhd_fst.mul analyticOnNhd_const).add analyticOnNhd_const,
    fun μ hμ ς => by
      dsimp only
      rw [hf, pow_one, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]⟩

/-- The numbers `ς_i`. -/
private theorem coord (i : ι) : PoleOn y fun (_ : X) (ς : ι → ℝ) => ς i := fun _ =>
  ⟨0, fun p => p.2 i, fun p _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).analyticAt p,
    fun μ _ ς => by rw [pow_zero, one_smul]⟩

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

/-- Squares. -/
private theorem sq (h : PoleOn y F) : PoleOn y fun x ς => F x ς ^ 2 := by
  simpa only [← pow_two] using h.mul h

/-- Finite sums. -/
private theorem sum {κ : Type*} (s : Finset κ) {F : κ → X → (ι → ℝ) → ℝ}
    (h : ∀ i, PoleOn y (F i)) : PoleOn y fun x ς => ∑ i ∈ s, F i x ς := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : ℝ)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end PoleOn

/-- The equation of one token has at most a pole along a line of inputs. -/
private theorem poleOn_tokenEq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq K] [DecidableEq V] (εq εk c : ℝ) (ϑ : V → ℝ) {z z' : Slot K V → X → ℝ} {y : X}
    {r r' : Slot K V → ℝ} (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hz' : ∀ i x (t : ℝ), z' i (x + t • y) = z' i x + t * r' i) (j : V) :
    PoleOn y fun x ς => tokenEq εq εk c ϑ (fun i => z i x) (fun i => z' i x) ς j := by
  have h1 : ∀ i, PoleOn y fun x ς => slotVal (fun i => z i x) ς i := fun i =>
    (PoleOn.affine (hz i)).mul (.coord i)
  have h2 : ∀ i, PoleOn y fun x ς => slotDot (fun i => z i x) (fun i => z' i x) ς i := fun i =>
    (PoleOn.affine (hz' i)).mul ((PoleOn.coord i).add (((PoleOn.affine (hz i)).mul (.coord i)).mul
      ((PoleOn.const 1).sub (.coord i))))
  have h3 : PoleOn y fun x ς => ∑ l, slotVal (fun i => z i x) ς (.q l)
      * slotVal (fun i => z i x) ς (.k l) := .sum _ fun l => (h1 _).mul (h1 _)
  have h4 : ∀ j, PoleOn y fun x ς => tokenNum (fun i => z i x) ς j := fun j =>
    ((PoleOn.coord Slot.b).mul h3).mul (h1 _)
  have h5 : PoleOn y fun x ς => tokenNumDot (fun i => z i x) (fun i => z' i x) ς j :=
    ((((PoleOn.affine (hz' .b)).mul ((PoleOn.coord Slot.b).mul ((PoleOn.const 1).sub
      (.coord Slot.b)))).mul h3).mul (h1 _)).add (((PoleOn.coord Slot.b).mul
        (.sum _ fun l => ((h2 _).mul (h1 _)).add ((h1 _).mul (h2 _)))).mul (h1 _)) |>.add
      (((PoleOn.coord Slot.b).mul h3).mul (h2 _))
  have h6 : ∀ (ε : ℝ) (a : K → Slot K V), PoleOn y fun x ς => sqNorm ε a (fun i => z i x) ς :=
    fun ε a => (PoleOn.sum _ fun l => (h1 (a l)).mul (h1 (a l))).add (.const ε)
  have h7 : ∀ a : K → Slot K V,
      PoleOn y fun x ς => sqNormDot a (fun i => z i x) (fun i => z' i x) ς :=
    fun a => .sum _ fun l => ((h2 (a l)).mul (h1 (a l))).add ((h1 (a l)).mul (h2 (a l)))
  have h8 := (h6 εq .q).mul (h6 εk .k)
  exact ((((PoleOn.const 2).mul h8).mul h5).sub ((h4 j).mul (((h7 .q).mul (h6 εk .k)).add
    ((h6 εq .q).mul (h7 .k))))).sub (((((PoleOn.const 2).mul h8).mul (.const (ϑ j))).mul
      (h4 j)).add ((((PoleOn.const 2).mul (.const c)).mul (.sum _ fun i =>
        (PoleOn.const (ϑ i)).mul (h4 i).sq)).mul (h4 j)))

/-- **The functions `s ↦ SiLU(s r_l)` are linearly independent,** if the positive numbers `r_l` are
linearly independent over `ℚ`. -/
theorem eq_zero_of_sum_silu {r : K → ℝ} (hr0 : ∀ l, 0 < r l) (hr : LinearIndependent ℚ r)
    {a : K → ℝ} (h : ∀ s : ℝ, ∑ l, a l * Skips.silu (s * r l) = 0) (l : K) : a l = 0 := by
  classical
  have hp : PoleOn (1 : ℝ) fun (s : ℝ) (ς : K → ℝ) => ∑ l, a l * (s * r l * ς l) :=
    .sum _ fun l => (PoleOn.const (a l)).mul ((PoleOn.affine (r := r l) (f := fun s => s * r l)
      fun x t => by rw [smul_eq_mul]; ring).mul (.coord l))
  have h1 : ∑ i, a i * (1 * r i * if i = l then 1 else 0) = 0 :=
    eq_zero_of_freeNumbers_line (fun _ => .sigmoid) (fun l (s : ℝ) => s * r l) 1 r
      (fun l x t => by rw [smul_eq_mul]; ring) (fun l => (hr0 l).ne') (fun l hl => by cases hl)
      (by simpa only [abs_of_pos (hr0 _)] using hr)
      (fun (s : ℝ) (ς : K → ℝ) => ∑ l, a l * (s * r l * ς l)) hp (fun s => h s) 1
      fun i => if i = l then 1 else 0
  simp only [one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h1
  exact (mul_eq_zero.1 h1).resolve_right (hr0 l).ne'

/-! ### The coefficients -/

/-- The equation of one token if only one channel of the queries, of the keys and of the values is
not zero: every motion vanishes, and so does `ϑ`. -/
private theorem eq_zero_of_coefficients {a k m a' k' m' g' εq εk c ϑ : ℝ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hm : m ≠ 0) (hεq : 0 < εq) (hεk : 0 < εk) (hc : c ≠ 0)
    (h : ∀ p q w b : ℝ, 2 * (((a * p) * (a * p) + εq) * ((k * q) * (k * q) + εk))
        * (g' * (b * (1 - b)) * ((a * p) * (k * q)) * (m * w)
          + b * ((a' * (p + a * p * (1 - p))) * (k * q) + (a * p) * (k' * (q + k * q * (1 - q))))
            * (m * w)
          + b * ((a * p) * (k * q)) * (m' * (w + m * w * (1 - w))))
      - b * ((a * p) * (k * q)) * (m * w)
        * (((a' * (p + a * p * (1 - p))) * (a * p) + (a * p) * (a' * (p + a * p * (1 - p))))
            * ((k * q) * (k * q) + εk)
          + ((a * p) * (a * p) + εq) * ((k' * (q + k * q * (1 - q))) * (k * q)
            + (k * q) * (k' * (q + k * q * (1 - q)))))
      - (2 * (((a * p) * (a * p) + εq) * ((k * q) * (k * q) + εk)) * ϑ
          * (b * ((a * p) * (k * q)) * (m * w))
        + 2 * c * (ϑ * (b * ((a * p) * (k * q)) * (m * w)) ^ 2)
          * (b * ((a * p) * (k * q)) * (m * w))) = 0) :
    ϑ = 0 ∧ g' = 0 ∧ m' = 0 ∧ a' = 0 ∧ k' = 0 := by
  -- divide by `2 b p q w`
  have H : ∀ p q w b : ℝ, p ≠ 0 → q ≠ 0 → w ≠ 0 → b ≠ 0 →
      (a ^ 2 * p ^ 2 + εq) * (k ^ 2 * q ^ 2 + εk) * (g' * (1 - b) * (a * k * m)
          + a' * (1 + a * (1 - p)) * (k * m) + k' * (1 + k * (1 - q)) * (a * m)
          + m' * (1 + m * (1 - w)) * (a * k) - ϑ * (a * k * m))
        - a * k * m * (a * a' * p ^ 2 * (1 + a * (1 - p)) * (k ^ 2 * q ^ 2 + εk)
          + k * k' * q ^ 2 * (1 + k * (1 - q)) * (a ^ 2 * p ^ 2 + εq))
        - c * ϑ * (b * p * q * w * (a * k * m)) ^ 2 * (a * k * m) = 0 := by
    intro p q w b hp hq hw hb
    refine mul_left_cancel₀ (a := 2 * (b * p * q * w)) (by positivity) ?_
    linear_combination h p q w b
  have hR : a ^ 2 * 1 ^ 2 + εq ≠ 0 := by positivity
  have hS : k ^ 2 * 1 ^ 2 + εk ≠ 0 := by positivity
  have h1 := H 1 1 1 1 one_ne_zero one_ne_zero one_ne_zero one_ne_zero
  have h2 := H 1 1 1 (-1) one_ne_zero one_ne_zero one_ne_zero (by norm_num)
  have h3 := H 1 1 1 2 one_ne_zero one_ne_zero one_ne_zero two_ne_zero
  -- the coefficient of `β²`
  have hϑ : ϑ = 0 := by
    have h4 : (c * (a * k * m) ^ 3) * ϑ = 0 := by
      linear_combination (-1 / 3) * h3 + (1 / 2) * h1 - (1 / 6) * h2
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  subst hϑ
  -- the coefficient of `β`
  have hg : g' = 0 := by
    have h4 : ((a ^ 2 * 1 ^ 2 + εq) * (k ^ 2 * 1 ^ 2 + εk) * (a * k * m)) * g' = 0 := by
      linear_combination (1 / 2) * h2 - (1 / 2) * h1
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  subst hg
  -- the coefficient of `ω`
  have hm' : m' = 0 := by
    have h4 : ((a ^ 2 * 1 ^ 2 + εq) * (k ^ 2 * 1 ^ 2 + εk) * (a * k * m)) * m' = 0 := by
      linear_combination h1 - H 1 1 2 1 one_ne_zero one_ne_zero two_ne_zero one_ne_zero
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  subst hm'
  have h5 := H 2 1 1 1 two_ne_zero one_ne_zero one_ne_zero one_ne_zero
  have h6 := H 1 2 1 1 one_ne_zero two_ne_zero one_ne_zero one_ne_zero
  have h7 := H 2 2 1 1 two_ne_zero two_ne_zero one_ne_zero one_ne_zero
  have h8 := H 1 (-1) 1 1 one_ne_zero (by norm_num) one_ne_zero one_ne_zero
  have h9 := H 2 (-1) 1 1 two_ne_zero (by norm_num) one_ne_zero one_ne_zero
  have h10 := H (-1) 1 1 1 (by norm_num) one_ne_zero one_ne_zero one_ne_zero
  have h11 := H (-1) 2 1 1 (by norm_num) two_ne_zero one_ne_zero one_ne_zero
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · -- the coefficient of `ξ η²`
    have h12 : (εq * a * k ^ 3 * m) * a' = 0 := by
      linear_combination (1 / 3) * (h6 - h7) - (1 / 2) * (h1 - h5) + (1 / 6) * (h8 - h9)
    exact (mul_eq_zero.1 h12).resolve_left (by positivity)
  · -- the coefficient of `η ξ²`
    have h12 : (εk * k * a ^ 3 * m) * k' = 0 := by
      linear_combination (1 / 3) * (h5 - h7) - (1 / 2) * (h1 - h6) + (1 / 6) * (h10 - h11)
    exact (mul_eq_zero.1 h12).resolve_left (by positivity)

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

/-- **One token of the memory of the delta rule:** let the arguments change by `t r_i` when the
input changes by `t y`, with positive numbers `r_i` that are linearly independent over `ℚ`, and let
their motions be affine along this line. If equation (9) for one token holds for all inputs, then
`ϑ = 0` and no argument moves. -/
theorem oneToken_rigid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty K]
    [Nonempty V] {εq εk c : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) (hc : c ≠ 0) {ϑ : V → ℝ}
    {z z' : Slot K V → X → ℝ} {y : X} {r r' : Slot K V → ℝ}
    (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hz' : ∀ i x (t : ℝ), z' i (x + t • y) = z' i x + t * r' i) (hr0 : ∀ i, 0 < r i)
    (hr : LinearIndependent ℚ r)
    (h : ∀ x j, tokenEq εq εk c ϑ (fun i => z i x) (fun i => z' i x)
      (fun i => Real.sigmoid (z i x)) j = 0) :
    ϑ = 0 ∧ ∀ i x, z' i x = 0 := by
  classical
  -- the numbers `ς` are independent of the input
  have hfree : ∀ x ς j, tokenEq εq εk c ϑ (fun i => z i x) (fun i => z' i x) ς j = 0 := by
    intro x ς j
    refine eq_zero_of_freeNumbers_line (fun _ => .sigmoid) z y r hz (fun i => (hr0 i).ne')
      (fun i hi => by cases hi) (by simpa only [abs_of_pos (hr0 _)] using hr)
      (fun x ς => tokenEq εq εk c ϑ (fun i => z i x) (fun i => z' i x) ς j)
      (poleOn_tokenEq εq εk c ϑ hz hz' j) (fun x => h x j) x ς
  -- inputs at which the arguments of one channel of each kind are not zero
  have key : ∀ x l j, z (.q l) x ≠ 0 → z (.k l) x ≠ 0 → z (.v j) x ≠ 0 →
      ϑ j = 0 ∧ z' .b x = 0 ∧ z' (.v j) x = 0 ∧ z' (.q l) x = 0 ∧ z' (.k l) x = 0 := by
    intro x l j h1 h2 h3
    refine eq_zero_of_coefficients h1 h2 h3 hεq hεk hc fun p q w b => ?_
    have h4 := hfree x (fun
      | .q i => if i = l then p else 0
      | .k i => if i = l then q else 0
      | .v i => if i = j then w else 0
      | .b => b) j
    simpa [tokenEq, tokenNum, tokenNumDot, sqNorm, sqNormDot, slotVal, slotDot, ite_pow,
      Finset.sum_add_distrib] using h4
  -- all other inputs lie on a line through such inputs
  have line : ∀ i l j, (∀ x, z (.q l) x ≠ 0 → z (.k l) x ≠ 0 → z (.v j) x ≠ 0 → z' i x = 0) →
      ∀ x, z' i x = 0 := by
    intro i l j hi x
    obtain ⟨T, hT⟩ := exists_pos_line (z₁ := z (.q l) x) (z₂ := z (.k l) x) (z₃ := z (.v j) x)
      (hr0 (.q l)) (hr0 (.k l)) (hr0 (.v j))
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
  refine ⟨funext fun j => ?_, fun i => ?_⟩
  · obtain ⟨T, hT⟩ := exists_pos_line (z₁ := z (.q l₀) 0) (z₂ := z (.k l₀) 0) (z₃ := z (.v j) 0)
      (hr0 (.q l₀)) (hr0 (.k l₀)) (hr0 (.v j))
    obtain ⟨h1, h2, h3⟩ := hT T le_rfl
    exact (key (0 + T • y) l₀ j (by rw [hz]; exact h1.ne') (by rw [hz]; exact h2.ne')
      (by rw [hz]; exact h3.ne')).1
  · cases i with
    | q l => exact line _ l j₀ fun x h1 h2 h3 => (key x l j₀ h1 h2 h3).2.2.2.1
    | k l => exact line _ l j₀ fun x h1 h2 h3 => (key x l j₀ h1 h2 h3).2.2.2.2
    | v j => exact line _ l₀ j fun x h1 h2 h3 => (key x l₀ j h1 h2 h3).2.2.1
    | b => exact line _ l₀ j₀ fun x h1 h2 h3 => (key x l₀ j₀ h1 h2 h3).2.1

end LinearHybrid.OneHead
