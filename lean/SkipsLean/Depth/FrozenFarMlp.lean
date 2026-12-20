import SkipsLean.Depth.FrozenMlp
import SkipsLean.Activations.GateFar

/-!
# GELU blocks without normalization: the later blocks are linear up to Gaussian terms

Note of 21 December 2026 ("GELU networks: the two cases left open"), Lemma 2.1 (The later blocks
are linear up to Gaussian terms). "Let `k ≤ L`, `ξ ∈ 𝒞`, let `η` be a direction of the weights of
the blocks `k+1, …, L` and of `D`, and let `κ < ρ_k(ξ)/2`. There are numbers `ϱ, t₀ > 0` such that,
for `t ≥ t₀`, the maps `u ↦ 𝓑_{>k}(t(ξ+u))` and `u ↦ 𝐃_θ𝓑_{>k}(t(ξ+u)) η` extend to holomorphic maps
on the rows `u ∈ ℂ^{1×d_model}` with `|u_i| ≤ ϱ` for all `i`, and there, at `h = t(ξ+u)`,
`‖𝓑_{>k}(h) − 𝓑°_{>k}(h)‖ ≤ e^{−κ t²}`, `‖𝐃_θ𝓑_{>k}(h) η − 𝐃_θ𝓑°_{>k}(h) η‖ ≤ e^{−κ t²}`."
Here `ρ_k(ξ)` is "the smallest squared slope of a hidden unit after `h_k`" along the frozen ray:
the smallest of the numbers `(n c_j)²` over the blocks `ℓ` after `h_k`, their hidden units `j`,
and the row `n` that block `ℓ` reads along the frozen ray from `ξ` (`frozenFrom`).

As Lemma D.11 of the dimension paper in `Depth/FrozenFar.lean`, the statement here is for real
`u`, with the bound for the derivative in the hidden state as a third clause in the place of the
holomorphic extension (the note uses the complex `u` only for Cauchy's estimate of this
derivative). The note states the lemma at `θ‡`; it is stated here for every `θ` that is good for
the cones, with the rate `κ` given by the frozen ray of that `θ` (at `θ‡` the frozen ray is
`ξ, λξ, λ²ξ, …`). A hidden state has the rows `T`, all of them in `C_k`, and `κ` is below half of
the squared slopes of all rows.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

open Filter

/-! ### Families that are exponentially small at a given rate, or polynomially bounded -/

/-- Eventually in `t`, uniformly in `i ∈ S`: `f t i ≤ c t^N e^{-a t²}`, with the rate `a`. -/
private def ExpR_fm {ι : Type*} (a : ℝ) (S : Set ι) (f : ℝ → ι → ℝ) : Prop :=
  ∃ c : ℝ, ∃ N : ℕ, ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ c * t ^ N * Real.exp (-(a * t ^ 2))

/-- Eventually in `t`, uniformly in `i ∈ S`: `f t i ≤ c t^N`. -/
private def PolyB_fm {ι : Type*} (S : Set ι) (f : ℝ → ι → ℝ) : Prop :=
  ∃ c : ℝ, ∃ N : ℕ, ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ c * t ^ N

section Asymptotics

variable {ι : Type*} {S : Set ι}

private theorem ExpR_fm.mono {a : ℝ} {f g : ℝ → ι → ℝ} (hg : ExpR_fm a S g)
    (h : ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ g t i) : ExpR_fm a S f := by
  obtain ⟨c, N, hb⟩ := hg
  exact ⟨c, N, by filter_upwards [hb, h] with t h1 h2 i hi using (h2 i hi).trans (h1 i hi)⟩

private theorem PolyB_fm.mono {f g : ℝ → ι → ℝ} (hg : PolyB_fm S g)
    (h : ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ g t i) : PolyB_fm S f := by
  obtain ⟨c, N, hb⟩ := hg
  exact ⟨c, N, by filter_upwards [hb, h] with t h1 h2 i hi using (h2 i hi).trans (h1 i hi)⟩

/-- `c t^N e^{-a t²}` itself. -/
private theorem expR_monomial_fm (a c : ℝ) (N : ℕ) :
    ExpR_fm a S (fun t _ => c * t ^ N * Real.exp (-(a * t ^ 2))) :=
  ⟨c, N, Eventually.of_forall fun _ _ _ => le_rfl⟩

/-- `c t^N` itself. -/
private theorem polyB_monomial_fm (c : ℝ) (N : ℕ) : PolyB_fm S (fun t _ => c * t ^ N) :=
  ⟨c, N, Eventually.of_forall fun _ _ _ => le_rfl⟩

/-- Helper: for `t ≥ 1`, `c t^N ≤ |c| t^M` when `N ≤ M`. -/
private theorem mul_pow_le_abs_mul_pow_fm {t : ℝ} (ht : 1 ≤ t) (c : ℝ) {N M : ℕ} (hNM : N ≤ M) :
    c * t ^ N ≤ |c| * t ^ M :=
  mul_le_mul (le_abs_self c) (pow_le_pow_right₀ ht hNM) (pow_nonneg (zero_le_one.trans ht) _)
    (abs_nonneg c)

/-- The sum of two families exponentially small at the rate `a` is exponentially small at the
rate `a`. -/
private theorem ExpR_fm.add {a : ℝ} {f g : ℝ → ι → ℝ} (hf : ExpR_fm a S f)
    (hg : ExpR_fm a S g) : ExpR_fm a S (fun t i => f t i + g t i) := by
  obtain ⟨c₁, N₁, h₁⟩ := hf
  obtain ⟨c₂, N₂, h₂⟩ := hg
  refine ⟨|c₁| + |c₂|, N₁ + N₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with t ht₁ ht₂ ht i hi
  have he := (Real.exp_pos (-(a * t ^ 2))).le
  calc f t i + g t i
      ≤ c₁ * t ^ N₁ * Real.exp (-(a * t ^ 2)) + c₂ * t ^ N₂ * Real.exp (-(a * t ^ 2)) :=
        add_le_add (ht₁ i hi) (ht₂ i hi)
    _ ≤ |c₁| * t ^ (N₁ + N₂) * Real.exp (-(a * t ^ 2))
          + |c₂| * t ^ (N₁ + N₂) * Real.exp (-(a * t ^ 2)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_pow_le_abs_mul_pow_fm ht c₁ (Nat.le_add_right _ _)) he)
          (mul_le_mul_of_nonneg_right (mul_pow_le_abs_mul_pow_fm ht c₂ (Nat.le_add_left _ _)) he)
    _ = (|c₁| + |c₂|) * t ^ (N₁ + N₂) * Real.exp (-(a * t ^ 2)) := by ring

/-- The sum of two polynomially bounded families is polynomially bounded. -/
private theorem PolyB_fm.add {f g : ℝ → ι → ℝ} (hf : PolyB_fm S f) (hg : PolyB_fm S g) :
    PolyB_fm S (fun t i => f t i + g t i) := by
  obtain ⟨c₁, N₁, h₁⟩ := hf
  obtain ⟨c₂, N₂, h₂⟩ := hg
  refine ⟨|c₁| + |c₂|, N₁ + N₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with t ht₁ ht₂ ht i hi
  calc f t i + g t i ≤ c₁ * t ^ N₁ + c₂ * t ^ N₂ := add_le_add (ht₁ i hi) (ht₂ i hi)
    _ ≤ |c₁| * t ^ (N₁ + N₂) + |c₂| * t ^ (N₁ + N₂) :=
        add_le_add (mul_pow_le_abs_mul_pow_fm ht c₁ (Nat.le_add_right _ _))
          (mul_pow_le_abs_mul_pow_fm ht c₂ (Nat.le_add_left _ _))
    _ = (|c₁| + |c₂|) * t ^ (N₁ + N₂) := by ring

/-- An exponentially small family times a polynomially bounded one (both nonnegative) is
exponentially small at the same rate. -/
private theorem ExpR_fm.mul {a : ℝ} {f g : ℝ → ι → ℝ} (hf : ExpR_fm a S f) (hg : PolyB_fm S g)
    (hf0 : ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ f t i) (hg0 : ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ g t i) :
    ExpR_fm a S (fun t i => f t i * g t i) := by
  obtain ⟨c₁, N₁, h₁⟩ := hf
  obtain ⟨c₂, N₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, N₁ + N₂, ?_⟩
  filter_upwards [h₁, h₂, hf0, hg0] with t ht₁ ht₂ hf0 hg0 i hi
  calc f t i * g t i ≤ (c₁ * t ^ N₁ * Real.exp (-(a * t ^ 2))) * (c₂ * t ^ N₂) :=
        mul_le_mul (ht₁ i hi) (ht₂ i hi) (hg0 i hi) ((hf0 i hi).trans (ht₁ i hi))
    _ = c₁ * c₂ * t ^ (N₁ + N₂) * Real.exp (-(a * t ^ 2)) := by ring

/-- A family exponentially small at a rate `a ≥ 0` is polynomially bounded. -/
private theorem ExpR_fm.polyB {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ι → ℝ} (hf : ExpR_fm a S f) :
    PolyB_fm S f := by
  obtain ⟨c, N, h⟩ := hf
  refine ⟨|c|, N, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with t ht ht0 i hi
  have he : Real.exp (-(a * t ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (pow_nonneg ht0 2)))
  calc f t i ≤ c * t ^ N * Real.exp (-(a * t ^ 2)) := ht i hi
    _ ≤ |c| * t ^ N * Real.exp (-(a * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg ht0 N))
          (Real.exp_pos _).le
    _ ≤ |c| * t ^ N * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg c) (pow_nonneg ht0 N))
    _ = |c| * t ^ N := mul_one _

/-- **Absorbing the powers of `t`:** a family exponentially small at the rate `a` is eventually
at most `e^{-κ t²}` for every `κ < a`. -/
private theorem ExpR_fm.bound {a κ : ℝ} (hκ : κ < a) {f : ℝ → ι → ℝ} (hf : ExpR_fm a S f) :
    ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ Real.exp (-(κ * t ^ 2)) := by
  obtain ⟨c, N, h⟩ := hf
  have hb : 0 < a - κ := sub_pos.2 hκ
  -- `|c| t^N e^{-(a - κ) t} → 0`
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) (a - κ) hb).const_mul |c|
  rw [mul_zero] at hlim
  filter_upwards [h, hlim.eventually (Iic_mem_nhds one_pos), eventually_ge_atTop 1]
    with t ht hl ht1 i hi
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  rw [Real.rpow_natCast] at hl
  -- `t ≤ t²`, so `e^{-(a - κ) t²} ≤ e^{-(a - κ) t}`
  have htp : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
  have h1 : Real.exp (-((a - κ) * t ^ 2)) ≤ Real.exp (-(a - κ) * t) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left htp hb.le
    linarith
  have hsplit : Real.exp (-(a * t ^ 2))
      = Real.exp (-((a - κ) * t ^ 2)) * Real.exp (-(κ * t ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc f t i ≤ c * t ^ N * Real.exp (-(a * t ^ 2)) := ht i hi
    _ ≤ |c| * t ^ N * Real.exp (-(a * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg ht0 N))
          (Real.exp_pos _).le
    _ = (|c| * (t ^ N * Real.exp (-((a - κ) * t ^ 2)))) * Real.exp (-(κ * t ^ 2)) := by
        rw [hsplit]; ring
    _ ≤ (|c| * (t ^ N * Real.exp (-(a - κ) * t))) * Real.exp (-(κ * t ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (pow_nonneg ht0 N)) (abs_nonneg c)) (Real.exp_pos _).le
    _ ≤ 1 * Real.exp (-(κ * t ^ 2)) := mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = Real.exp (-(κ * t ^ 2)) := one_mul _

/-- A family exponentially small at a rate `a > 0` is eventually at most any `ε > 0`. -/
private theorem ExpR_fm.eventually_le {a : ℝ} (ha : 0 < a) {f : ℝ → ι → ℝ}
    (hf : ExpR_fm a S f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ i ∈ S, f t i ≤ ε := by
  have h := hf.bound (half_lt_self ha)
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(a / 2 * t ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (half_pos ha))
  filter_upwards [h, hlim.eventually (Iic_mem_nhds hε)] with t ht hl i hi
  exact (ht i hi).trans hl

end Asymptotics

/-! ### Matrices: entries and the elementwise norm -/

/-- An entry of a product: `|(M N)_{ik}| ≤ n ‖M‖ ‖N‖`. -/
private theorem abs_mul_apply_le_fm {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (M : Matrix m n ℝ) (N : Matrix n o ℝ) (i : m) (k : o) :
    |(M * N) i k| ≤ Fintype.card n * ‖M‖ * ‖N‖ := by
  rw [Matrix.mul_apply]
  calc |∑ j, M i j * N j k| ≤ ∑ j, |M i j * N j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖M‖ * ‖N‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        have h1 : |M i j| ≤ ‖M‖ := by
          rw [← Real.norm_eq_abs]; exact Matrix.norm_apply_le_norm M
        have h2 : |N j k| ≤ ‖N‖ := by
          rw [← Real.norm_eq_abs]; exact Matrix.norm_apply_le_norm N
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card n * ‖M‖ * ‖N‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- A matrix whose entries are at most `r` has the norm at most `r`. -/
private theorem norm_le_of_abs_le_fm {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ}
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, |M i j| ≤ r) : ‖M‖ ≤ r :=
  (Matrix.norm_le_iff hr).2 fun i j => by rw [Real.norm_eq_abs]; exact h i j

/-- `‖M N‖ ≤ n ‖M‖ ‖N‖` for the elementwise norm. -/
private theorem norm_mul_le_fm {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (M : Matrix m n ℝ) (N : Matrix n o ℝ) : ‖M * N‖ ≤ Fintype.card n * ‖M‖ * ‖N‖ :=
  norm_le_of_abs_le_fm (by positivity) fun i k => abs_mul_apply_le_fm M N i k

/-! ### The hidden units of an MLP block, with any activation values -/

/-- The outputs of the hidden units of an MLP block whose unit `j` has the activation `a j`:
entry `(τ, j)` is `a_j(P_{τ j})` for the pre-activations `P`. -/
private def qm_fm {m ι : Type*} (a : ι → ℝ → ℝ) (P : Matrix m ι ℝ) : Matrix m ι ℝ :=
  Matrix.of fun τ j => a j (P τ j)

/-- The derivative of `qm_fm a` at `P` along `Pd`, for activations with the derivatives
`a' j`. -/
private def dqm_fm {m ι : Type*} (a' : ι → ℝ → ℝ) (P Pd : Matrix m ι ℝ) : Matrix m ι ℝ :=
  Matrix.of fun τ j => a' j (P τ j) * Pd τ j

private theorem qm_sub_fm {m ι : Type*} (a b : ι → ℝ → ℝ) (P : Matrix m ι ℝ) :
    qm_fm a P - qm_fm b P = qm_fm (fun j z => a j z - b j z) P := by
  ext τ j; simp only [qm_fm, Matrix.sub_apply, Matrix.of_apply]

private theorem dqm_sub_fm {m ι : Type*} (a' b' : ι → ℝ → ℝ) (P Pd : Matrix m ι ℝ) :
    dqm_fm a' P Pd - dqm_fm b' P Pd = dqm_fm (fun j z => a' j z - b' j z) P Pd := by
  ext τ j; simp only [dqm_fm, Matrix.sub_apply, Matrix.of_apply]; ring

private theorem norm_qm_le_fm {m ι : Type*} [Fintype m] [Fintype ι] {a : ι → ℝ → ℝ}
    {P : Matrix m ι ℝ} {α : ℝ} (hα : 0 ≤ α) (ha : ∀ τ j, |a j (P τ j)| ≤ α) :
    ‖qm_fm a P‖ ≤ α :=
  norm_le_of_abs_le_fm hα fun τ j => by simp only [qm_fm, Matrix.of_apply]; exact ha τ j

private theorem norm_dqm_le_fm {m ι : Type*} [Fintype m] [Fintype ι] {a' : ι → ℝ → ℝ}
    {P Pd : Matrix m ι ℝ} {α' D : ℝ} (hα' : 0 ≤ α') (hD : 0 ≤ D)
    (ha : ∀ τ j, |a' j (P τ j)| ≤ α') (hPd : ∀ τ j, |Pd τ j| ≤ D) :
    ‖dqm_fm a' P Pd‖ ≤ α' * D :=
  norm_le_of_abs_le_fm (mul_nonneg hα' hD) fun τ j => by
    simp only [dqm_fm, Matrix.of_apply, abs_mul]
    exact mul_le_mul (ha τ j) (hPd τ j) (abs_nonneg _) hα'

/-- `qm_fm a (c P) = c qm_fm a P` for activations homogeneous of degree one. -/
private theorem qm_smul_fm {m ι : Type*} {a : ι → ℝ → ℝ} (ha : ∀ j c z, a j (c * z) = c * a j z)
    (c : ℝ) (P : Matrix m ι ℝ) : qm_fm a (c • P) = c • qm_fm a P := by
  ext τ j
  simp only [qm_fm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ha]

/-- `qm_fm a (P + Q) = qm_fm a P + qm_fm a Q` for additive activations. -/
private theorem qm_add_fm {m ι : Type*} {a : ι → ℝ → ℝ} (ha : ∀ j z w, a j (z + w) = a j z + a j w)
    (P Q : Matrix m ι ℝ) : qm_fm a (P + Q) = qm_fm a P + qm_fm a Q := by
  ext τ j
  simp only [qm_fm, Matrix.of_apply, Matrix.add_apply, ha]

/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMulF_fm {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n o ℝ} {A' : Matrix m n ℝ} {B' : Matrix n o ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper: the line `s ↦ a + s b` has the velocity `b`. -/
private theorem hasDerivAt_lineF_fm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

/-- The derivative of `s ↦ qm_fm a (P s)`. -/
private theorem hasDerivAt_qm_fm {m ι : Type*} [Fintype m] [Fintype ι] {a a' : ι → ℝ → ℝ}
    (ha : ∀ j z, HasDerivAt (a j) (a' j z) z) {P : ℝ → Matrix m ι ℝ}
    {Pd : Matrix m ι ℝ} {τ : ℝ} (hP : HasDerivAt P Pd τ) :
    HasDerivAt (fun s => qm_fm a (P s)) (dqm_fm a' (P τ) Pd) τ :=
  hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j =>
    (ha j (P τ t j)).comp τ (hasDerivAt_pi.1 (hasDerivAt_pi.1 hP t) j)

/-- The block along a line of hidden states: `s ↦ qm_fm a ((h + s v) W) V` has the derivative
`dqm_fm a' (h W) (v W) V` at `0`. -/
private theorem hasDerivAt_block_line_fm {m ι n : Type*} [Fintype m] [Fintype ι] [Fintype n]
    {a a' : ι → ℝ → ℝ} (ha : ∀ j z, HasDerivAt (a j) (a' j z) z) (W : Matrix n ι ℝ)
    (V : Matrix ι n ℝ) (h v : Matrix m n ℝ) :
    HasDerivAt (fun s : ℝ => qm_fm a ((h + s • v) * W) * V) (dqm_fm a' (h * W) (v * W) * V) 0 := by
  have hP := hasDerivAt_matMulF_fm (hasDerivAt_lineF_fm h v) (hasDerivAt_const (0 : ℝ) W)
  have hQ := hasDerivAt_matMulF_fm (hasDerivAt_qm_fm ha hP) (hasDerivAt_const (0 : ℝ) V)
  simp only [zero_smul, add_zero, Matrix.mul_zero] at hQ
  exact hQ

/-- The block along a line of weights: `s ↦ qm_fm a (h (W + s ηW)) (V + s ηV)` has the derivative
`dqm_fm a' (h W) (h ηW) V + qm_fm a (h W) ηV` at `0`. -/
private theorem hasDerivAt_block_params_fm {m ι n : Type*} [Fintype m] [Fintype ι] [Fintype n]
    {a a' : ι → ℝ → ℝ} (ha : ∀ j z, HasDerivAt (a j) (a' j z) z) (W ηW : Matrix n ι ℝ)
    (V ηV : Matrix ι n ℝ) (h : Matrix m n ℝ) :
    HasDerivAt (fun s : ℝ => qm_fm a (h * (W + s • ηW)) * (V + s • ηV))
      (dqm_fm a' (h * W) (h * ηW) * V + qm_fm a (h * W) * ηV) 0 := by
  have hP := hasDerivAt_matMulF_fm (hasDerivAt_const (0 : ℝ) h) (hasDerivAt_lineF_fm W ηW)
  have hQ := hasDerivAt_matMulF_fm (hasDerivAt_qm_fm ha hP) (hasDerivAt_lineF_fm V ηV)
  simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add] at hQ
  exact hQ

/-! ### Frozen hidden units -/

open Classical in
/-- The value of a frozen unit: `z` if the unit is active, `0` otherwise. -/
private noncomputable def aF_fm {ι : Type*} (s : Finset ι) (j : ι) (z : ℝ) : ℝ :=
  if j ∈ s then z else 0

open Classical in
/-- Its derivative: `1` if the unit is active, `0` otherwise. -/
private noncomputable def aF'_fm {ι : Type*} (s : Finset ι) (j : ι) (_z : ℝ) : ℝ :=
  if j ∈ s then 1 else 0

private theorem aF_of_mem_fm {ι : Type*} {s : Finset ι} {j : ι} (h : j ∈ s) (z : ℝ) :
    aF_fm s j z = z := by
  unfold aF_fm; simp [h]

private theorem aF_of_notMem_fm {ι : Type*} {s : Finset ι} {j : ι} (h : j ∉ s) (z : ℝ) :
    aF_fm s j z = 0 := by
  unfold aF_fm; simp [h]

private theorem aF'_of_mem_fm {ι : Type*} {s : Finset ι} {j : ι} (h : j ∈ s) (z : ℝ) :
    aF'_fm s j z = 1 := by
  unfold aF'_fm; simp [h]

private theorem aF'_of_notMem_fm {ι : Type*} {s : Finset ι} {j : ι} (h : j ∉ s) (z : ℝ) :
    aF'_fm s j z = 0 := by
  unfold aF'_fm; simp [h]

private theorem hasDerivAt_aF_fm {ι : Type*} (s : Finset ι) (j : ι) (z : ℝ) :
    HasDerivAt (aF_fm s j) (aF'_fm s j z) z := by
  by_cases h : j ∈ s
  · have e : aF_fm s j = id := funext fun y => aF_of_mem_fm h y
    rw [e, aF'_of_mem_fm h]
    exact hasDerivAt_id z
  · have e : aF_fm s j = fun _ => 0 := funext fun y => aF_of_notMem_fm h y
    rw [e, aF'_of_notMem_fm h]
    exact hasDerivAt_const z 0

private theorem aF_mul_fm {ι : Type*} (s : Finset ι) (j : ι) (c z : ℝ) :
    aF_fm s j (c * z) = c * aF_fm s j z := by
  by_cases h : j ∈ s
  · rw [aF_of_mem_fm h, aF_of_mem_fm h]
  · rw [aF_of_notMem_fm h, aF_of_notMem_fm h, mul_zero]

private theorem aF_add_fm {ι : Type*} (s : Finset ι) (j : ι) (z w : ℝ) :
    aF_fm s j (z + w) = aF_fm s j z + aF_fm s j w := by
  by_cases h : j ∈ s
  · rw [aF_of_mem_fm h, aF_of_mem_fm h, aF_of_mem_fm h]
  · rw [aF_of_notMem_fm h, aF_of_notMem_fm h, aF_of_notMem_fm h, add_zero]

private theorem abs_aF_le_fm {ι : Type*} (s : Finset ι) (j : ι) (z : ℝ) :
    |aF_fm s j z| ≤ |z| := by
  by_cases h : j ∈ s
  · rw [aF_of_mem_fm h]
  · rw [aF_of_notMem_fm h, abs_zero]; exact abs_nonneg z

private theorem abs_aF'_le_fm {ι : Type*} (s : Finset ι) (j : ι) (z : ℝ) :
    |aF'_fm s j z| ≤ 1 := by
  by_cases h : j ∈ s
  · rw [aF'_of_mem_fm h, abs_one]
  · rw [aF'_of_notMem_fm h, abs_zero]; exact zero_le_one

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- The fixed map of an MLP block is `qm_fm` with the activation. -/
private theorem mlp_f_eq_fm {σ : ℝ → ℝ} (ℓ : Fin L) (P : Matrix T (hid ℓ) ℝ) :
    (Arch.mlp (T := T) (d := d) σ id hid).f ℓ P = qm_fm (fun _ => σ) P := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- The fixed map of a frozen MLP block is `qm_fm` with the frozen values. -/
private theorem frozenMlp_f_eq_fm (A : ∀ ℓ, Finset (hid ℓ)) (ℓ : Fin L)
    (P : Matrix T (hid ℓ) ℝ) :
    (Arch.frozenMlp (T := T) (d := d) A).f ℓ P = qm_fm (aF_fm (A ℓ)) P := by
  ext τ j
  simp only [qm_fm, Matrix.of_apply]
  by_cases h : j ∈ A ℓ
  · rw [aF_of_mem_fm h]
    exact Set.indicator_of_mem (Finset.mem_coe.2 h) _
  · rw [aF_of_notMem_fm h]
    exact Set.indicator_of_notMem (fun h' => h (Finset.mem_coe.1 h')) _

/-! ### One gate far from zero -/

section Gate

variable {σ σ' : ℝ → ℝ} {p : ℕ}

/-- For `2 ≤ y ≤ z`: `|σ(z) − z| ≤ z e^{−y^p/p}` and `|σ'(z) − 1| ≤ 4 z² e^{−y^p/p}`. -/
private theorem gate_pos_bound_fm (hg : GateFar σ σ' p) {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |σ z - z| ≤ z * Real.exp (-(y ^ p / p)) ∧
      |σ' z - 1| ≤ 4 * z ^ 2 * Real.exp (-(y ^ p / p)) := by
  obtain ⟨h1, h2, h3⟩ := hg.gap z (hy.trans hyz)
  have hp : (0 : ℝ) < p := by exact_mod_cast hg.one_le
  have hz0 : 0 ≤ z := by linarith
  -- `y ↦ e^{−y^p/p}` is decreasing
  have he : Real.exp (-(z ^ p / p)) ≤ Real.exp (-(y ^ p / p)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hyz p) hp.le))
  have hδ : 0 ≤ z - σ z := le_trans (by positivity) h1
  constructor
  · rw [abs_sub_comm, abs_of_nonneg hδ]
    exact h2.trans (mul_le_mul_of_nonneg_left he hz0)
  · rw [abs_sub_comm]
    calc |1 - σ' z| ≤ 4 * z * (z - σ z) := h3
      _ ≤ 4 * z * (z * Real.exp (-(y ^ p / p))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left he hz0)) (by positivity)
      _ = 4 * z ^ 2 * Real.exp (-(y ^ p / p)) := by ring

/-- For `2 ≤ y ≤ −z`: `|σ(z)| ≤ −z e^{−y^p/p}` and `|σ'(z)| ≤ 4 z² e^{−y^p/p}`, by (24). -/
private theorem gate_neg_bound_fm (hg : GateFar σ σ' p) {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ -z) :
    |σ z| ≤ -z * Real.exp (-(y ^ p / p)) ∧ |σ' z| ≤ 4 * z ^ 2 * Real.exp (-(y ^ p / p)) := by
  obtain ⟨h1, h2⟩ := gate_pos_bound_fm hg hy hyz
  obtain ⟨n1, n2⟩ := hg.neg (-z)
  rw [neg_neg] at n1 n2
  rw [n1, n2, abs_neg, abs_sub_comm, abs_sub_comm 1, ← neg_sq z]
  exact ⟨h1, h2⟩

/-- **One gate** (the note's "one gate"): the activation against the frozen unit, for a
pre-activation `z` with the sign of the unit and `|z| ≥ y ≥ 2`. -/
private theorem gate_aF_bound_fm {ι : Type*} (hg : GateFar σ σ' p) (s : Finset ι) (j : ι)
    {y z : ℝ} (hy : 2 ≤ y) (hpos : j ∈ s → y ≤ z) (hneg : j ∉ s → y ≤ -z) :
    |σ z - aF_fm s j z| ≤ |z| * Real.exp (-(y ^ p / p)) ∧
      |σ' z - aF'_fm s j z| ≤ 4 * |z| ^ 2 * Real.exp (-(y ^ p / p)) := by
  rw [sq_abs]
  by_cases hj : j ∈ s
  · rw [aF_of_mem_fm hj, aF'_of_mem_fm hj]
    have hz := hpos hj
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z)]
    exact gate_pos_bound_fm hg hy hz
  · rw [aF_of_notMem_fm hj, aF'_of_notMem_fm hj, sub_zero, sub_zero]
    have hz := hneg hj
    rw [abs_of_nonpos (by linarith : z ≤ 0)]
    exact gate_neg_bound_fm hg hy hz

end Gate

/-! ### One block far out in its cone -/

section Block

variable {σ σ' : ℝ → ℝ}

/-- **The block far out in its cone, with the rate.** At `h = t (H + U)`, with the
pre-activations of `H` of the signs of the active set `s` and at least `μ + ν` away from zero,
and `‖U‖ ≤ ϱ` small (so that `U` moves them by at most `ν`): the MLP block minus the frozen
block, and the same for their derivatives along `v` (`‖v‖ ≤ 1`) and along the direction
`(ηW, ηV)` of the weights, are exponentially small in `t` at the rate `μ²/2`, and the
derivatives of the MLP block are polynomially bounded. -/
private theorem block_bounds_fm {m ι n : Type*} [Fintype m] [Fintype ι] [Fintype n]
    (hg : GateFar σ σ' 2) (s : Finset ι) (W ηW : Matrix n ι ℝ) (V ηV : Matrix ι n ℝ)
    (H : Matrix m n ℝ) {μ ν : ℝ} (hμ : 0 < μ)
    (hpos : ∀ τ, ∀ j ∈ s, μ + ν ≤ (H * W) τ j)
    (hneg : ∀ τ, ∀ j ∉ s, (H * W) τ j ≤ -(μ + ν))
    {ϱ : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ : Fintype.card n * ϱ * ‖W‖ ≤ ν)
    (S : Set (Matrix m n ℝ × Matrix m n ℝ)) (hS : ∀ i ∈ S, ‖i.1‖ ≤ ϱ ∧ ‖i.2‖ ≤ 1) :
    ExpR_fm (μ ^ 2 / 2) S (fun t i => ‖qm_fm (fun _ => σ) ((t • (H + i.1)) * W) * V
        - qm_fm (aF_fm s) ((t • (H + i.1)) * W) * V‖) ∧
    PolyB_fm S (fun t i => ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W) (i.2 * W) * V‖) ∧
    ExpR_fm (μ ^ 2 / 2) S (fun t i =>
      ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W) (i.2 * W) * V
        - dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) (i.2 * W) * V‖) ∧
    PolyB_fm S (fun t i => ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W)
        ((t • (H + i.1)) * ηW) * V + qm_fm (fun _ => σ) ((t • (H + i.1)) * W) * ηV‖) ∧
    ExpR_fm (μ ^ 2 / 2) S (fun t i => ‖(dqm_fm (fun _ => σ') ((t • (H + i.1)) * W)
        ((t • (H + i.1)) * ηW) * V + qm_fm (fun _ => σ) ((t • (H + i.1)) * W) * ηV)
        - (dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) ((t • (H + i.1)) * ηW) * V
          + qm_fm (aF_fm s) ((t • (H + i.1)) * W) * ηV)‖) := by
  -- the rate `a = μ²/2`, and the bounds `R₀, R₁, R₂` of the entries
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = μ ^ 2 / 2 := ⟨_, rfl⟩
  rw [← ha_def]
  have ha0 : 0 ≤ a := by rw [ha_def]; positivity
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = Fintype.card n * (‖H‖ + ϱ) * ‖W‖ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = Fintype.card n * ‖W‖ := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = Fintype.card n * (‖H‖ + ϱ) * ‖ηW‖ := ⟨_, rfl⟩
  have hR₀0 : 0 ≤ R₀ := by rw [hR₀]; positivity
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hR₂0 : 0 ≤ R₂ := by rw [hR₂]; positivity
  -- the entries, for `t ≥ max 1 (2/μ)` and `i ∈ S`, and one gate for each unit
  have key : ∀ t : ℝ, max 1 (2 / μ) ≤ t → ∀ i ∈ S,
      (∀ τ r, |((t • (H + i.1)) * W) τ r| ≤ t * R₀) ∧ (∀ τ r, |(i.2 * W) τ r| ≤ R₁) ∧
      (∀ τ r, |((t • (H + i.1)) * ηW) τ r| ≤ t * R₂) ∧
      (∀ τ j, |σ (((t • (H + i.1)) * W) τ j)
          - aF_fm s j (((t • (H + i.1)) * W) τ j)| ≤ t * R₀ * Real.exp (-(a * t ^ 2))) ∧
      (∀ τ j, |σ' (((t • (H + i.1)) * W) τ j)
          - aF'_fm s j (((t • (H + i.1)) * W) τ j)|
        ≤ 4 * (t * R₀) ^ 2 * Real.exp (-(a * t ^ 2))) := by
    intro t ht i hi
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have htμ : 2 ≤ t * μ := (div_le_iff₀ hμ).1 ((le_max_right _ _).trans ht)
    obtain ⟨hU, hv⟩ := hS i hi
    -- entries of `t (H + U) M`
    have hent : ∀ (M : Matrix n ι ℝ) τ r,
        |((t • (H + i.1)) * M) τ r| ≤ t * (Fintype.card n * (‖H‖ + ϱ) * ‖M‖) := by
      intro M τ r
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ((abs_mul_apply_le_fm _ _ _ _).trans ?_) ht0
      have : ‖H + i.1‖ ≤ ‖H‖ + ϱ := (norm_add_le _ _).trans (by linarith)
      gcongr
    have hP : ∀ τ r, |((t • (H + i.1)) * W) τ r| ≤ t * R₀ := by rw [hR₀]; exact hent W
    -- the rate: `e^{−(tμ)²/2} = e^{−a t²}`
    have hrate : Real.exp (-((t * μ) ^ 2 / ((2 : ℕ) : ℝ))) = Real.exp (-(a * t ^ 2)) := by
      rw [ha_def]; congr 1; push_cast; ring
    refine ⟨hP, fun τ r => ?_, by rw [hR₂]; exact hent ηW, fun τ j => ?_, fun τ j => ?_⟩
    · calc |(i.2 * W) τ r| ≤ Fintype.card n * ‖i.2‖ * ‖W‖ := abs_mul_apply_le_fm _ _ _ _
        _ ≤ Fintype.card n * 1 * ‖W‖ := by gcongr
        _ = R₁ := by rw [hR₁, mul_one]
    all_goals
      -- the pre-activation `z` has the sign of the unit, `|z| ≥ t μ`
      have hz : ((t • (H + i.1)) * W) τ j = t * ((H * W) τ j + (i.1 * W) τ j) := by
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hUW : |(i.1 * W) τ j| ≤ ν := by
        refine (abs_mul_apply_le_fm _ _ _ _).trans (le_trans ?_ hϱ)
        gcongr
      have hUW' := abs_le.1 hUW
      have hpos' : j ∈ s → t * μ ≤ ((t • (H + i.1)) * W) τ j := fun hj => by
        rw [hz]
        have := hpos τ j hj
        exact mul_le_mul_of_nonneg_left (by linarith) ht0
      have hneg' : j ∉ s → t * μ ≤ -((t • (H + i.1)) * W) τ j := fun hj => by
        rw [hz, ← mul_neg]
        have := hneg τ j hj
        exact mul_le_mul_of_nonneg_left (by linarith) ht0
      obtain ⟨g1, g2⟩ := gate_aF_bound_fm hg s j htμ hpos' hneg'
      rw [hrate] at g1 g2
    · exact g1.trans (mul_le_mul_of_nonneg_right (hP τ _) (Real.exp_pos _).le)
    · refine g2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      gcongr
      exact hP τ _
  -- the value of the block
  have hx : ExpR_fm a S (fun t i => ‖qm_fm (fun _ => σ) ((t • (H + i.1)) * W) * V
      - qm_fm (aF_fm s) ((t • (H + i.1)) * W) * V‖) := by
    refine (expR_monomial_fm (S := S) a (Fintype.card ι * R₀ * ‖V‖) 1).mono ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 / μ))] with t ht i hi
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
    obtain ⟨-, -, -, g1, -⟩ := key t ht i hi
    have b1 : ‖qm_fm (fun _ => σ) ((t • (H + i.1)) * W) - qm_fm (aF_fm s) ((t • (H + i.1)) * W)‖
        ≤ t * R₀ * Real.exp (-(a * t ^ 2)) := by
      rw [qm_sub_fm]; exact norm_qm_le_fm (by positivity) g1
    rw [← Matrix.sub_mul]
    exact (norm_mul_le_fm _ _).trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg _)) (norm_nonneg _)) (le_of_eq (by ring)))
  -- the derivative in the hidden state
  have hww : ExpR_fm a S (fun t i =>
      ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W) (i.2 * W) * V
        - dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) (i.2 * W) * V‖) := by
    refine (expR_monomial_fm (S := S) a (Fintype.card ι * (4 * R₀ ^ 2 * R₁) * ‖V‖) 2).mono ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 / μ))] with t ht i hi
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
    obtain ⟨-, hv, -, -, g2⟩ := key t ht i hi
    have b3 : ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W) (i.2 * W)
        - dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) (i.2 * W)‖
        ≤ 4 * (t * R₀) ^ 2 * Real.exp (-(a * t ^ 2)) * R₁ := by
      rw [dqm_sub_fm]; exact norm_dqm_le_fm (by positivity) hR₁0 g2 hv
    rw [← Matrix.sub_mul]
    exact (norm_mul_le_fm _ _).trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b3 (Nat.cast_nonneg _)) (norm_nonneg _)) (le_of_eq (by ring)))
  have hw0 : PolyB_fm S (fun t i =>
      ‖dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) (i.2 * W) * V‖) := by
    refine (polyB_monomial_fm (S := S) (Fintype.card ι * R₁ * ‖V‖) 0).mono ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 / μ))] with t ht i hi
    obtain ⟨-, hv, -, -, -⟩ := key t ht i hi
    have b4 : ‖dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) (i.2 * W)‖ ≤ 1 * R₁ :=
      norm_dqm_le_fm zero_le_one hR₁0 (fun τ j => abs_aF'_le_fm s j _) hv
    exact (norm_mul_le_fm _ _).trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b4 (Nat.cast_nonneg _)) (norm_nonneg _)) (le_of_eq (by ring)))
  -- the direction of the weights: `q − q° = (dqm − dqm°) V + (qm − qm°) ηV`
  have hsplit : ∀ A₁ A₂ B₁ B₂ : Matrix m ι ℝ,
      (A₁ * V + B₁ * ηV) - (A₂ * V + B₂ * ηV) = (A₁ - A₂) * V + (B₁ - B₂) * ηV := by
    intro A₁ A₂ B₁ B₂
    rw [Matrix.sub_mul, Matrix.sub_mul]
    abel
  have hqq : ExpR_fm a S (fun t i => ‖(dqm_fm (fun _ => σ') ((t • (H + i.1)) * W)
        ((t • (H + i.1)) * ηW) * V + qm_fm (fun _ => σ) ((t • (H + i.1)) * W) * ηV)
        - (dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) ((t • (H + i.1)) * ηW) * V
          + qm_fm (aF_fm s) ((t • (H + i.1)) * W) * ηV)‖) := by
    refine ((expR_monomial_fm (S := S) a (Fintype.card ι * (4 * R₀ ^ 2 * R₂) * ‖V‖) 3).add
      (expR_monomial_fm (S := S) a (Fintype.card ι * R₀ * ‖ηV‖) 1)).mono ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 / μ))] with t ht i hi
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
    obtain ⟨-, -, hQ, g1, g2⟩ := key t ht i hi
    have b1 : ‖qm_fm (fun _ => σ) ((t • (H + i.1)) * W) - qm_fm (aF_fm s) ((t • (H + i.1)) * W)‖
        ≤ t * R₀ * Real.exp (-(a * t ^ 2)) := by
      rw [qm_sub_fm]; exact norm_qm_le_fm (by positivity) g1
    have b3 : ‖dqm_fm (fun _ => σ') ((t • (H + i.1)) * W) ((t • (H + i.1)) * ηW)
        - dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) ((t • (H + i.1)) * ηW)‖
        ≤ 4 * (t * R₀) ^ 2 * Real.exp (-(a * t ^ 2)) * (t * R₂) := by
      rw [dqm_sub_fm]; exact norm_dqm_le_fm (by positivity) (by positivity) g2 hQ
    rw [hsplit]
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_mul_le_fm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b3 (Nat.cast_nonneg _)) (norm_nonneg _)))
      ((norm_mul_le_fm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg _)) (norm_nonneg _)))) (le_of_eq ?_))
    ring
  have hq0 : PolyB_fm S (fun t i => ‖dqm_fm (aF'_fm s) ((t • (H + i.1)) * W)
        ((t • (H + i.1)) * ηW) * V + qm_fm (aF_fm s) ((t • (H + i.1)) * W) * ηV‖) := by
    refine (polyB_monomial_fm (S := S)
      (Fintype.card ι * R₂ * ‖V‖ + Fintype.card ι * R₀ * ‖ηV‖) 1).mono ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 / μ))] with t ht i hi
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
    obtain ⟨hP, -, hQ, -, -⟩ := key t ht i hi
    have b2 : ‖qm_fm (aF_fm s) ((t • (H + i.1)) * W)‖ ≤ t * R₀ :=
      norm_qm_le_fm (by positivity) fun τ j => (abs_aF_le_fm s j _).trans (hP τ j)
    have b4 : ‖dqm_fm (aF'_fm s) ((t • (H + i.1)) * W) ((t • (H + i.1)) * ηW)‖ ≤ 1 * (t * R₂) :=
      norm_dqm_le_fm zero_le_one (by positivity) (fun τ j => abs_aF'_le_fm s j _) hQ
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_mul_le_fm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b4 (Nat.cast_nonneg _)) (norm_nonneg _)))
      ((norm_mul_le_fm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg _)) (norm_nonneg _)))) (le_of_eq ?_))
    ring
  exact ⟨hx, (hw0.add (hww.polyB ha0)).mono
      (Eventually.of_forall fun t i _ => norm_le_insert' _ _),
    hww, (hq0.add (hqq.polyB ha0)).mono (Eventually.of_forall fun t i _ => norm_le_insert' _ _),
    hqq⟩

end Block

/-! ### The chain rule through one block, for any architecture without normalization -/

/-- Helper: for `Φ` differentiable at `(x, y)`, the derivatives of its two partial maps, along `b`
and `a`, add up to its derivative along `(a, b)`. -/
private theorem fderiv_partial_add_fm {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ (fun y' => Φ x y') y b + fderiv ℝ (fun x' => Φ x' y) x a
      = fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y) (a, b) := by
  have h1 : HasFDerivAt (fun x' => Φ x' y)
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x := by
    have hc := hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact hc
  have h2 : HasFDerivAt (fun y' => Φ x y')
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    zero_add, add_zero]

/-- The chain rule for `𝓑_{>ℓ-1} = 𝓑_{>ℓ} ∘ g_ℓ` along `v`, with the derivative `w` of the block
along the line `h + s v`. -/
private theorem fderiv_suffix_castSucc_line_fm (A : Arch T d L) (hχ : A.χ = id)
    (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (θ : Params A dIn dOut) (ℓ : Fin L)
    (h v w : Matrix T d ℝ)
    (hw : HasDerivAt (fun s : ℝ => A.f ℓ ((h + s • v) * θ.read ℓ) * θ.write ℓ) w 0) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.castSucc h') h v
      = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.succ h')
          (A.f ℓ (h * θ.read ℓ) * θ.write ℓ) w := by
  have hB := differentiable_suffix A θ hχ hf ℓ.succ
  have hB' := differentiable_suffix A θ hχ hf ℓ.castSucc
  have e1 : HasDerivAt (fun s : ℝ => suffix A 0 θ ℓ.castSucc (h + s • v))
      (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.castSucc h') h v) 0 := by
    have hc := (hB' h).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_lineF_fm h v) (by simp)
    exact hc
  have e2 : HasDerivAt (fun s : ℝ => suffix A 0 θ ℓ.castSucc (h + s • v))
      (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.succ h')
        (A.f ℓ (h * θ.read ℓ) * θ.write ℓ) w) 0 := by
    have hc := (hB (A.f ℓ (h * θ.read ℓ) * θ.write ℓ)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw
      (by simp)
    have hfun : (fun s : ℝ => suffix A 0 θ ℓ.castSucc (h + s • v))
        = (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.succ h') ∘
          fun s : ℝ => A.f ℓ ((h + s • v) * θ.read ℓ) * θ.write ℓ := by
      funext s
      rw [suffix_castSucc_eq_comp A θ hχ ℓ]
      rfl
    rw [hfun]
    exact hc
  exact e1.unique e2

/-- The chain rule for `θ ↦ 𝓑_{>ℓ-1}(h) = 𝓑_{>ℓ}(g_ℓ(h))` along `η`, with the derivative `w` of
the block along the line of weights `θ + s η`. -/
private theorem fderiv_params_suffix_castSucc_line_fm (A : Arch T d L) (hχ : A.χ = id)
    (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (θ η : Params A dIn dOut) (ℓ : Fin L)
    (h w : Matrix T d ℝ)
    (hw : HasDerivAt (fun s : ℝ =>
      A.f ℓ (h * (θ.read ℓ + s • η.read ℓ)) * (θ.write ℓ + s • η.write ℓ)) w 0) :
    fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' ℓ.castSucc h) θ η
      = fderiv ℝ (fun θ' : Params A dIn dOut =>
          suffix A 0 θ' ℓ.succ (A.f ℓ (h * θ.read ℓ) * θ.write ℓ)) θ η
        + fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.succ h')
          (A.f ℓ (h * θ.read ℓ) * θ.write ℓ) w := by
  have hΦ := differentiable_suffix_prod A (dIn := dIn) (dOut := dOut) hχ hf ℓ.succ
  have hP := differentiable_params_suffix A (dIn := dIn) (dOut := dOut) hχ hf ℓ.castSucc h
  have e1 : HasDerivAt (fun s : ℝ => suffix A 0 (θ + s • η) ℓ.castSucc h)
      (fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' ℓ.castSucc h) θ η) 0 := by
    have hc := (hP θ).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_lineF_fm θ η) (by simp)
    exact hc
  have e2 : HasDerivAt (fun s : ℝ => suffix A 0 (θ + s • η) ℓ.castSucc h)
      (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 ℓ.succ p.2)
        (θ, A.f ℓ (h * θ.read ℓ) * θ.write ℓ) (η, w)) 0 := by
    have hc := (hΦ (θ, A.f ℓ (h * θ.read ℓ) * θ.write ℓ)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_lineF_fm θ η).prodMk hw) (by simp)
    have hfun : (fun s : ℝ => suffix A 0 (θ + s • η) ℓ.castSucc h)
        = (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 ℓ.succ p.2) ∘
          fun s : ℝ => (θ + s • η,
            A.f ℓ (h * (θ.read ℓ + s • η.read ℓ)) * (θ.write ℓ + s • η.write ℓ)) := by
      funext s
      simp only [Function.comp_apply, suffix_castSucc, hχ, id, Pi.zero_apply, Matrix.mul_zero,
        zero_add, Params.add_read, Params.smul_read, Params.add_write, Params.smul_write]
    rw [hfun]
    exact hc
  calc _ = fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 ℓ.succ p.2)
        (θ, A.f ℓ (h * θ.read ℓ) * θ.write ℓ) (η, w) := e1.unique e2
    _ = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ ℓ.succ h')
          (A.f ℓ (h * θ.read ℓ) * θ.write ℓ) w
        + fderiv ℝ (fun θ' : Params A dIn dOut =>
          suffix A 0 θ' ℓ.succ (A.f ℓ (h * θ.read ℓ) * θ.write ℓ)) θ η :=
      (fderiv_partial_add_fm (Φ := fun θ' h' => suffix A 0 θ' ℓ.succ h') (hΦ _) η w).symm
    _ = _ := add_comm _ _

/-! ### The two networks through block `ℓ` -/

omit [Fintype d] [DecidableEq d] in
/-- The fixed map of a frozen MLP block is differentiable. -/
private theorem differentiable_f_frozenMlp_fm (A : ∀ ℓ, Finset (hid ℓ)) (ℓ : Fin L) :
    Differentiable ℝ ((Arch.frozenMlp (T := T) (d := d) A).f ℓ) := by
  have hfe : (Arch.frozenMlp (T := T) (d := d) A).f ℓ = qm_fm (aF_fm (A ℓ)) :=
    funext (frozenMlp_f_eq_fm A ℓ)
  rw [hfe]
  refine differentiable_pi.2 fun t => differentiable_pi.2 fun i => ?_
  have he : Differentiable ℝ fun M : Matrix T (hid ℓ) ℝ => M t i :=
    differentiable_pi.1 (differentiable_pi.1 differentiable_id t) i
  have ha : Differentiable ℝ (aF_fm (A ℓ) i) := fun z =>
    (hasDerivAt_aF_fm (A ℓ) i z).differentiableAt
  have hc := ha.comp he
  exact hc

omit [Fintype d] [DecidableEq d] in
/-- The fixed map of an MLP block with GELU is differentiable. -/
private theorem differentiable_f_mlp_fm (ℓ : Fin L) :
    Differentiable ℝ ((Arch.mlp (T := T) (d := d) gelu id hid).f ℓ) :=
  differentiable_f_mlp (fun z => (gateFar_gelu.hasDerivAt z).differentiableAt) ℓ

/-- The MLP network through block `ℓ`: `𝓑_{>ℓ-1}(h) = 𝓑_{>ℓ}(qm σ (h W) V)`. -/
private theorem suffix_mlp_castSucc_fm
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h : Matrix T d ℝ) :
    suffix (Arch.mlp gelu id hid) 0 θ ℓ.castSucc h
      = suffix (Arch.mlp gelu id hid) 0 θ ℓ.succ
          (qm_fm (fun _ => gelu) (h * θ.read ℓ) * θ.write ℓ) := by
  rw [suffix_castSucc_eq_comp _ θ rfl ℓ]
  rfl

/-- The frozen network through block `ℓ`: `𝓑°_{>ℓ-1}(h) = 𝓑°_{>ℓ}(qm aF (h W) V)`. -/
private theorem suffix_frozenMlp_castSucc_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h : Matrix T d ℝ) :
    suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.castSucc h
      = suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ
          (qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * θ.write ℓ) := by
  rw [suffix_castSucc_eq_comp _ _ rfl ℓ, Function.comp_apply, frozenMlp_f_eq_fm]
  rfl

/-- The derivative of the MLP network through block `ℓ`, along `v`. -/
private theorem fderiv_mlp_castSucc_fm
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h v : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ ℓ.castSucc h') h v
      = fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ ℓ.succ h')
          (qm_fm (fun _ => gelu) (h * θ.read ℓ) * θ.write ℓ)
          (dqm_fm (fun _ => geluDeriv) (h * θ.read ℓ) (v * θ.read ℓ) * θ.write ℓ) :=
  fderiv_suffix_castSucc_line_fm _ rfl differentiable_f_mlp_fm θ ℓ h v _
    (hasDerivAt_block_line_fm (a := fun _ => gelu) (fun _ z => gateFar_gelu.hasDerivAt z) _ _ h v)

/-- The derivative of the frozen network through block `ℓ`, along `v`. -/
private theorem fderiv_frozenMlp_castSucc_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h v : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ =>
        suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.castSucc h') h v
      = fderiv ℝ (fun h' : Matrix T d ℝ =>
          suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ h')
          (qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * θ.write ℓ)
          (dqm_fm (aF'_fm (A ℓ)) (h * θ.read ℓ) (v * θ.read ℓ) * θ.write ℓ) := by
  have hfe : (Arch.frozenMlp (T := T) (d := d) A).f ℓ = qm_fm (aF_fm (A ℓ)) :=
    funext (frozenMlp_f_eq_fm A ℓ)
  have c := fderiv_suffix_castSucc_line_fm (Arch.frozenMlp A) rfl
    (differentiable_f_frozenMlp_fm A) (θ.toFrozenMlp A) ℓ h v
    (dqm_fm (aF'_fm (A ℓ)) (h * θ.read ℓ) (v * θ.read ℓ) * θ.write ℓ) (by
      rw [hfe]
      exact hasDerivAt_block_line_fm (hasDerivAt_aF_fm (A ℓ)) (θ.read ℓ) (θ.write ℓ) h v)
  rw [hfe] at c
  exact c

/-- The derivative of the MLP network through block `ℓ` in the weights, along `η`. -/
private theorem fderiv_params_mlp_castSucc_fm
    (θ η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h : Matrix T d ℝ) :
    fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
        suffix (Arch.mlp gelu id hid) 0 θ' ℓ.castSucc h) θ η
      = fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
          suffix (Arch.mlp gelu id hid) 0 θ' ℓ.succ
            (qm_fm (fun _ => gelu) (h * θ.read ℓ) * θ.write ℓ)) θ η
        + fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ ℓ.succ h')
          (qm_fm (fun _ => gelu) (h * θ.read ℓ) * θ.write ℓ)
          (dqm_fm (fun _ => geluDeriv) (h * θ.read ℓ) (h * η.read ℓ) * θ.write ℓ
            + qm_fm (fun _ => gelu) (h * θ.read ℓ) * η.write ℓ) :=
  fderiv_params_suffix_castSucc_line_fm _ rfl differentiable_f_mlp_fm θ η ℓ h _
    (hasDerivAt_block_params_fm (a := fun _ => gelu) (fun _ z => gateFar_gelu.hasDerivAt z)
      _ _ _ _ h)

/-- The derivative of the frozen network through block `ℓ` in the weights, along `η`. -/
private theorem fderiv_params_frozenMlp_castSucc_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (ℓ : Fin L)
    (h : Matrix T d ℝ) :
    fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ' ℓ.castSucc h) (θ.toFrozenMlp A) (η.toFrozenMlp A)
      = fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
          suffix (Arch.frozenMlp A) 0 θ' ℓ.succ
            (qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * θ.write ℓ))
          (θ.toFrozenMlp A) (η.toFrozenMlp A)
        + fderiv ℝ (fun h' : Matrix T d ℝ =>
            suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ h')
          (qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * θ.write ℓ)
          (dqm_fm (aF'_fm (A ℓ)) (h * θ.read ℓ) (h * η.read ℓ) * θ.write ℓ
            + qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * η.write ℓ) := by
  have hfe : (Arch.frozenMlp (T := T) (d := d) A).f ℓ = qm_fm (aF_fm (A ℓ)) :=
    funext (frozenMlp_f_eq_fm A ℓ)
  have c := fderiv_params_suffix_castSucc_line_fm (Arch.frozenMlp A) rfl
    (differentiable_f_frozenMlp_fm A) (θ.toFrozenMlp A) (η.toFrozenMlp A) ℓ h
    (dqm_fm (aF'_fm (A ℓ)) (h * θ.read ℓ) (h * η.read ℓ) * θ.write ℓ
      + qm_fm (aF_fm (A ℓ)) (h * θ.read ℓ) * η.write ℓ) (by
      rw [hfe]
      exact hasDerivAt_block_params_fm (hasDerivAt_aF_fm (A ℓ)) (θ.read ℓ) (η.read ℓ)
        (θ.write ℓ) (η.write ℓ) h)
  rw [hfe] at c
  exact c

/-! ### The frozen network is linear in the hidden state -/

/-- The frozen network after `h_k` is additive and homogeneous in the hidden state, at every
weights `θ'`. -/
private theorem suffix_frozenMlp_linear_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (k : Fin (L + 1)) :
    (∀ x y : Matrix T d ℝ, suffix (Arch.frozenMlp A) 0 θ' k (x + y)
      = suffix (Arch.frozenMlp A) 0 θ' k x + suffix (Arch.frozenMlp A) 0 θ' k y) ∧
    (∀ (c : ℝ) (x : Matrix T d ℝ), suffix (Arch.frozenMlp A) 0 θ' k (c • x)
      = c • suffix (Arch.frozenMlp A) 0 θ' k x) := by
  induction k using Fin.reverseInduction with
  | last =>
    -- `𝓑°_{>L}(h) = h D`
    rw [suffix_last_eq_mul _ θ' rfl]
    exact ⟨fun x y => Matrix.add_mul x y _, fun c x => Matrix.smul_mul c x _⟩
  | cast ℓ ih =>
    -- `𝓑°_{>ℓ-1} = 𝓑°_{>ℓ} ∘ g°_ℓ`, and `g°_ℓ` is linear
    rw [suffix_castSucc_eq_comp _ θ' rfl ℓ]
    refine ⟨fun x y => ?_, fun c x => ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, frozenMlp_f_eq_fm,
        frozenMlp_f_eq_fm, frozenMlp_f_eq_fm, Matrix.add_mul, qm_add_fm (aF_add_fm (A ℓ)),
        Matrix.add_mul, ih.1]
    · rw [Function.comp_apply, Function.comp_apply, frozenMlp_f_eq_fm, frozenMlp_f_eq_fm,
        Matrix.smul_mul, qm_smul_fm (aF_mul_fm (A ℓ)), Matrix.smul_mul, ih.2]

/-- The frozen network after `h_k`, as a linear map of the hidden state. -/
private noncomputable def frozenLin_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (k : Fin (L + 1)) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ where
  toFun := suffix (Arch.frozenMlp A) 0 θ' k
  map_add' := (suffix_frozenMlp_linear_fm A θ' k).1
  map_smul' := (suffix_frozenMlp_linear_fm A θ' k).2

/-- The derivative in the weights of the frozen network after `h_k`, as a linear map of the
hidden state. -/
private noncomputable def frozenParLin_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ' η' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (k : Fin (L + 1)) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ where
  toFun x := fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
    suffix (Arch.frozenMlp A) 0 θ'' k x) θ' η'
  map_add' x y := by
    have hd : ∀ z : Matrix T d ℝ, DifferentiableAt ℝ
        (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
          suffix (Arch.frozenMlp A) 0 θ'' k z) θ' := fun z =>
      differentiable_params_suffix _ rfl (differentiable_f_frozenMlp_fm A) k z θ'
    have e : (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ'' k (x + y))
        = fun θ'' => suffix (Arch.frozenMlp A) 0 θ'' k x
          + suffix (Arch.frozenMlp A) 0 θ'' k y :=
      funext fun θ'' => (suffix_frozenMlp_linear_fm A θ'' k).1 x y
    rw [e]
    exact DFunLike.congr_fun (fderiv_fun_add (hd x) (hd y)) η'
  map_smul' c x := by
    have hd : DifferentiableAt ℝ
        (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
          suffix (Arch.frozenMlp A) 0 θ'' k x) θ' :=
      differentiable_params_suffix _ rfl (differentiable_f_frozenMlp_fm A) k x θ'
    have e : (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ'' k (c • x))
        = fun θ'' => c • suffix (Arch.frozenMlp A) 0 θ'' k x :=
      funext fun θ'' => (suffix_frozenMlp_linear_fm A θ'' k).2 c x
    rw [e]
    exact DFunLike.congr_fun (fderiv_fun_const_smul hd c) η'

/-- A linear map between finite-dimensional normed spaces is bounded. -/
private theorem exists_norm_le_fm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖l x‖ ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _,
    fun x => (LinearMap.toContinuousLinearMap l).le_opNorm x⟩

/-- The derivative of a linear map on a finite-dimensional space is the map itself. -/
private theorem fderiv_linMap_fm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →ₗ[ℝ] F)
    (x v : E) : fderiv ℝ (fun y => l y) x v = l v := by
  have h := (LinearMap.toContinuousLinearMap l).fderiv (x := x)
  rw [LinearMap.coe_toContinuousLinearMap'] at h
  change fderiv ℝ (⇑l) x v = l v
  rw [h]
  rfl

/-- **The frozen network after `h_k`** (step 4 of the proof of the template): it is bounded by
`C ‖x‖`, its derivative in the hidden state is itself, and its derivative in the weights along
`η'` is a linear map bounded by `C ‖x‖`. -/
private theorem frozen_bounds_fm (A : ∀ ℓ, Finset (hid ℓ))
    (θ' η' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (k : Fin (L + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Matrix T d ℝ,
      ‖suffix (Arch.frozenMlp A) 0 θ' k x - suffix (Arch.frozenMlp A) 0 θ' k y‖
          ≤ C * ‖x - y‖ ∧
      ‖suffix (Arch.frozenMlp A) 0 θ' k x‖ ≤ C * ‖x‖ ∧
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.frozenMlp A) 0 θ' k h') y x
          = suffix (Arch.frozenMlp A) 0 θ' k x ∧
      ‖fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' k x) θ' η'
          - fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' k y) θ' η'‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_le_fm (frozenLin_fm A θ' k)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_le_fm (frozenParLin_fm A θ' η' k)
  refine ⟨C₁ + C₂, by positivity, fun x y => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hC₁ (x - y)
    rw [map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (hC₁ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact fderiv_linMap_fm (frozenLin_fm A θ' k) y x
  · have h := hC₂ (x - y)
    rw [map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-! ### Putting the bounds together -/

/-- **Step 5, abstractly, at the rate `a`.** The network after the block (`G`, its derivative
`DG` in the hidden state, its derivative `P` in the weights) and the frozen one (`G₀`, `DG₀`,
`P₀`), at the outputs `x` and `x₀` of the MLP and the frozen block, with the directions `w`, `w₀`
(in the hidden state) and `q`, `q₀` (in the weights) through the block: if the networks after the
block are `e^{−a t²}`-close at `x` (the induction hypothesis), the frozen one is Lipschitz with
polynomial growth between `x₀` and `x`, and the block bounds hold at the rate `a`, then the three
differences before the block are exponentially small at the rate `a`. -/
private theorem combine_bounds_fm {ι X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {S : Set ι} (G G₀ P P₀ : X → Y) (DG DG₀ : X → X → Y)
    (hlin : ∀ x a b, DG₀ x a - DG₀ x b = DG₀ x (a - b))
    (x x₀ w w₀ q q₀ : ℝ → ι → X) {a C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hx : ExpR_fm a S fun t i => ‖x t i - x₀ t i‖)
    (hw : PolyB_fm S fun t i => ‖w t i‖) (hww : ExpR_fm a S fun t i => ‖w t i - w₀ t i‖)
    (hq : PolyB_fm S fun t i => ‖q t i‖) (hqq : ExpR_fm a S fun t i => ‖q t i - q₀ t i‖)
    (hnet : ∀ᶠ t in atTop, ∀ i ∈ S,
      (‖G (x t i) - G₀ (x t i)‖ ≤ Real.exp (-(a * t ^ 2)) ∧
        (∀ v, ‖DG (x t i) v - DG₀ (x t i) v‖ ≤ Real.exp (-(a * t ^ 2)) * ‖v‖) ∧
        ‖P (x t i) - P₀ (x t i)‖ ≤ Real.exp (-(a * t ^ 2))) ∧
      (‖G₀ (x t i) - G₀ (x₀ t i)‖ ≤ C * t ^ N * ‖x t i - x₀ t i‖ ∧
        (∀ v, ‖DG₀ (x t i) v - DG₀ (x₀ t i) v‖ ≤ C * t ^ N * ‖x t i - x₀ t i‖ * ‖v‖) ∧
        (∀ v, ‖DG₀ (x₀ t i) v‖ ≤ C * t ^ N * ‖v‖) ∧
        ‖P₀ (x t i) - P₀ (x₀ t i)‖ ≤ C * t ^ N * ‖x t i - x₀ t i‖)) :
    ExpR_fm a S (fun t i => ‖G (x t i) - G₀ (x₀ t i)‖) ∧
    ExpR_fm a S (fun t i => ‖DG (x t i) (w t i) - DG₀ (x₀ t i) (w₀ t i)‖) ∧
    ExpR_fm a S (fun t i =>
      ‖(P (x t i) + DG (x t i) (q t i)) - (P₀ (x₀ t i) + DG₀ (x₀ t i) (q₀ t i))‖) := by
  have he : ExpR_fm a S (fun t (_ : ι) => Real.exp (-(a * t ^ 2))) :=
    (expR_monomial_fm a 1 0).mono (Eventually.of_forall fun t i _ => by simp)
  have hCt : PolyB_fm S (fun t (_ : ι) => C * t ^ N) := polyB_monomial_fm C N
  have hCt0 : ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ C * t ^ N := by
    filter_upwards [eventually_ge_atTop 0] with t ht i _ using mul_nonneg hC (pow_nonneg ht N)
  have hn : ∀ f : ℝ → ι → X, ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ ‖f t i‖ := fun f =>
    Eventually.of_forall fun _ _ _ => norm_nonneg _
  have he0 : ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ Real.exp (-(a * t ^ 2)) :=
    Eventually.of_forall fun _ _ _ => (Real.exp_pos _).le
  -- `‖x − x₀‖ C t^N` is exponentially small
  have hxC := hx.mul hCt (hn _) hCt0
  have hxC0 : ∀ᶠ t in atTop, ∀ i ∈ S, 0 ≤ ‖x t i - x₀ t i‖ * (C * t ^ N) := by
    filter_upwards [hCt0] with t h i hi using mul_nonneg (norm_nonneg _) (h i hi)
  -- the derivative of the networks after the block, along `u` and `u₀`
  have hD : ∀ u u₀ : ℝ → ι → X, (PolyB_fm S fun t i => ‖u t i‖) →
      (ExpR_fm a S fun t i => ‖u t i - u₀ t i‖) →
      ExpR_fm a S (fun t i => ‖DG (x t i) (u t i) - DG₀ (x₀ t i) (u₀ t i)‖) := by
    intro u u₀ hu huu
    refine (((he.mul hu he0 (hn _)).add (hxC.mul hu hxC0 (hn _))).add
      (huu.mul hCt (hn _) hCt0)).mono ?_
    filter_upwards [hnet] with t hb i hi
    obtain ⟨⟨-, h2, -⟩, -, h5, h6, -⟩ := hb i hi
    have t1 := norm_sub_le_norm_sub_add_norm_sub (DG (x t i) (u t i)) (DG₀ (x t i) (u t i))
      (DG₀ (x₀ t i) (u₀ t i))
    have t2 := norm_sub_le_norm_sub_add_norm_sub (DG₀ (x t i) (u t i)) (DG₀ (x₀ t i) (u t i))
      (DG₀ (x₀ t i) (u₀ t i))
    rw [hlin] at t2
    have b2 := h2 (u t i)
    have b5 := h5 (u t i)
    have b6 := h6 (u t i - u₀ t i)
    nlinarith
  refine ⟨?_, hD w w₀ hw hww, ?_⟩
  · refine (he.add hxC).mono ?_
    filter_upwards [hnet] with t hb i hi
    obtain ⟨⟨h1, -, -⟩, h4, -, -, -⟩ := hb i hi
    have t1 := norm_sub_le_norm_sub_add_norm_sub (G (x t i)) (G₀ (x t i)) (G₀ (x₀ t i))
    nlinarith
  · refine ((he.add hxC).add (hD q q₀ hq hqq)).mono ?_
    filter_upwards [hnet] with t hb i hi
    obtain ⟨⟨-, -, h3⟩, -, -, -, h7⟩ := hb i hi
    have e : (P (x t i) + DG (x t i) (q t i)) - (P₀ (x₀ t i) + DG₀ (x₀ t i) (q₀ t i))
        = (P (x t i) - P₀ (x₀ t i)) + (DG (x t i) (q t i) - DG₀ (x₀ t i) (q₀ t i)) := by abel
    rw [e]
    have t1 := norm_add_le (P (x t i) - P₀ (x₀ t i))
      (DG (x t i) (q t i) - DG₀ (x₀ t i) (q₀ t i))
    have t2 := norm_sub_le_norm_sub_add_norm_sub (P (x t i)) (P₀ (x t i)) (P₀ (x₀ t i))
    nlinarith

/-! ### The frozen ray -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- The frozen ray from a row of `C_k` stays in the cones: `frozenFrom θ A k ξ j ∈ C_j` for
`j ≥ k`, by (K2). -/
private theorem frozenFrom_mem_fm {C : Fin (L + 1) → Set (d → ℝ)} {A : ∀ ℓ, Finset (hid ℓ)}
    {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (k : Fin (L + 1)) (ξ : d → ℝ) (hξ : ξ ∈ C k) :
    ∀ j : Fin (L + 1), k ≤ j → frozenFrom θ A k ξ j ∈ C j := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hk
    have h0 : k = 0 := le_antisymm hk (Fin.zero_le _)
    subst h0
    rw [frozenFrom_zero]
    exact hξ
  | succ m ih =>
    intro hk
    rw [frozenFrom_succ]
    by_cases hm : k ≤ m.castSucc
    · -- after `h_k`: the frozen block maps `C_m` into `C_{m+1}`
      simp only [hm, ↓reduceIte]
      exact hθ.frozen_mem m _ (ih hm)
    · -- `k = m + 1`: the ray starts at `ξ`
      simp only [hm, ↓reduceIte]
      have hkm : k = m.succ := by
        apply le_antisymm hk
        rw [not_le, Fin.lt_def] at hm
        rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_succ, Fin.val_castSucc] at hm ⊢
        omega
      rw [hkm] at hξ
      exact hξ

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The frozen ray from `h_ℓ` (block `ℓ` reading `h_ℓ`), after `h_{ℓ+1}`, is the frozen ray from
`h_{ℓ+1}` at the image `g°_ℓ(ξ)`. -/
private theorem frozenFrom_castSucc_succ_fm
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (A : ∀ ℓ, Finset (hid ℓ))
    (ℓ : Fin L) (ξ : d → ℝ) :
    ∀ j : Fin (L + 1), ℓ.succ ≤ j →
      frozenFrom θ A ℓ.castSucc ξ j = frozenFrom θ A ℓ.succ (frozenMlp θ ℓ (A ℓ) ξ) j := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro h
    exact absurd h (not_le.2 (Fin.succ_pos ℓ))
  | succ m ih =>
    intro h
    rw [frozenFrom_succ, frozenFrom_succ]
    by_cases hm : ℓ.succ ≤ m.castSucc
    · -- both rays apply the frozen block `m`
      have h2 : ℓ.castSucc ≤ m.castSucc := le_trans Fin.castSucc_lt_succ.le hm
      simp only [hm, h2, ↓reduceIte]
      rw [ih hm]
    · -- `m = ℓ`: both are `g°_ℓ(ξ)`
      have hml : m = ℓ := by
        rw [Fin.le_iff_val_le_val] at h hm
        simp only [Fin.val_succ, Fin.val_castSucc] at h hm
        exact Fin.ext (by omega)
      subst hml
      simp only [hm, le_refl, ↓reduceIte]
      rw [frozenFrom_self]

/-- A finite family of strict lower bounds leaves room: there is `c'` strictly between `c` and
every `f a`. -/
private theorem exists_between_finite_fm {α : Type*} [Finite α] (f : α → ℝ) {c : ℝ}
    (hf : ∀ a, c < f a) : ∃ c', c < c' ∧ ∀ a, c' < f a := by
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨c + 1, by linarith, fun a => (IsEmpty.false a).elim⟩
  | inr h =>
    obtain ⟨a₀, ha₀⟩ := Finite.exists_min f
    exact ⟨(c + f a₀) / 2, by linarith [hf a₀], fun a => by linarith [ha₀ a, hf a₀]⟩

/-! ### The induction -/

/-- The claim at `k`, with the explicit rate. -/
private def FarRate_fm (C : Fin (L + 1) → Set (d → ℝ)) (A : ∀ ℓ, Finset (hid ℓ))
    (θ η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (k : Fin (L + 1)) : Prop :=
  ∀ H : Matrix T d ℝ, (∀ t, H t ∈ C k) → ∀ κ : ℝ,
    (∀ ℓ : Fin L, k ≤ ℓ.castSucc → ∀ (t : T) (j : hid ℓ),
      2 * κ < (frozenFrom θ A k (H t) ℓ.castSucc ⬝ᵥ (θ.read ℓ)ᵀ j) ^ 2) →
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ U : Matrix T d ℝ, ‖U‖ ≤ ϱ →
      ‖suffix (Arch.mlp gelu id hid) 0 θ k (s • (H + U))
          - suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k (s • (H + U))‖
        ≤ Real.exp (-(κ * s ^ 2)) ∧
      (∀ v : Matrix T d ℝ,
        ‖fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ k h')
              (s • (H + U)) v
            - fderiv ℝ (fun h' : Matrix T d ℝ =>
                suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k h') (s • (H + U)) v‖
          ≤ Real.exp (-(κ * s ^ 2)) * ‖v‖) ∧
      ‖fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
              suffix (Arch.mlp gelu id hid) 0 θ' k (s • (H + U))) θ η
          - fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
              suffix (Arch.frozenMlp A) 0 θ' k (s • (H + U))) (θ.toFrozenMlp A)
              (η.toFrozenMlp A)‖
        ≤ Real.exp (-(κ * s ^ 2))

/-- `k = L`: both networks are `h ↦ h D`, and all three differences vanish. -/
private theorem farRate_last_fm {C : Fin (L + 1) → Set (d → ℝ)} {A : ∀ ℓ, Finset (hid ℓ)}
    (θ η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) :
    FarRate_fm C A θ η (Fin.last L) := by
  intro H _ κ _
  refine ⟨1, one_pos, 0, fun s _ U _ => ⟨?_, fun v => ?_, ?_⟩⟩
  · rw [suffix_last_eq_mul _ θ rfl, suffix_last_eq_mul _ (θ.toFrozenMlp A) rfl,
      show (θ.toFrozenMlp A).D = θ.D from rfl, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · rw [fderiv_suffix_last _ θ rfl, fderiv_suffix_last _ (θ.toFrozenMlp A) rfl,
      show (θ.toFrozenMlp A).D = θ.D from rfl, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg v)
  · rw [fderiv_params_suffix_last _ θ rfl, fderiv_params_suffix_last _ (θ.toFrozenMlp A) rfl,
      show (η.toFrozenMlp A).D = η.D from rfl, sub_self, norm_zero]
    exact (Real.exp_pos _).le

/-- **The step from `ℓ + 1` to `ℓ`**: the bounds after block `ℓ`, at every `H'` with rows in
`C_{ℓ+1}` and every rate below the slopes along the frozen ray from `H'`, give them before the
block, at every `H` with rows in `C_ℓ` and every rate below the slopes along the frozen ray from
`H`. -/
private theorem farRate_castSucc_fm {C : Fin (L + 1) → Set (d → ℝ)} {A : ∀ ℓ, Finset (hid ℓ)}
    {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ)
    (η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut)
    (ℓ : Fin L) (ih : FarRate_fm C A θ η ℓ.succ) : FarRate_fm C A θ η ℓ.castSucc := by
  intro H hH κ hκ
  -- step 1: every slope after `h_ℓ` is positive, since the frozen ray stays in the cones (K1)
  have hslope : ∀ ℓ' : Fin L, ℓ.castSucc ≤ ℓ'.castSucc → ∀ (τ : T) (j : hid ℓ'),
      0 < (frozenFrom θ A ℓ.castSucc (H τ) ℓ'.castSucc ⬝ᵥ (θ.read ℓ')ᵀ j) ^ 2 := by
    intro ℓ' hℓ' τ j
    have hm := frozenFrom_mem_fm hθ ℓ.castSucc (H τ) (hH τ) ℓ'.castSucc hℓ'
    have hne : frozenFrom θ A ℓ.castSucc (H τ) ℓ'.castSucc ⬝ᵥ (θ.read ℓ')ᵀ j ≠ 0 := by
      by_cases hj : j ∈ A ℓ'
      · exact (hθ.gate_pos ℓ' _ hm j hj).ne'
      · exact (hθ.gate_neg ℓ' _ hm j hj).ne
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  -- step 2: a rate `κ'' > max κ 0` with `2κ''` still below every slope after `h_ℓ`
  obtain ⟨c', hc', hc'f⟩ := exists_between_finite_fm
    (fun a : (Σ ℓ' : Fin L, T × hid ℓ') => if ℓ.castSucc ≤ a.1.castSucc then
      (frozenFrom θ A ℓ.castSucc (H a.2.1) a.1.castSucc ⬝ᵥ (θ.read a.1)ᵀ a.2.2) ^ 2
      else max (2 * κ) 0 + 1) (c := max (2 * κ) 0) (fun a => by
        split_ifs with h
        · exact max_lt (hκ _ h _ _) (hslope _ h _ _)
        · linarith)
  obtain ⟨κ'', hκ''⟩ : ∃ κ'' : ℝ, κ'' = c' / 2 := ⟨_, rfl⟩
  have hκκ : κ < κ'' := by have := le_max_left (2 * κ) 0; rw [hκ'']; linarith
  have hκ0 : 0 < κ'' := by have := le_max_right (2 * κ) 0; rw [hκ'']; linarith
  have hκs : ∀ ℓ' : Fin L, ℓ.castSucc ≤ ℓ'.castSucc → ∀ (τ : T) (j : hid ℓ'),
      2 * κ'' < (frozenFrom θ A ℓ.castSucc (H τ) ℓ'.castSucc ⬝ᵥ (θ.read ℓ')ᵀ j) ^ 2 := by
    intro ℓ' h τ j
    have := hc'f ⟨ℓ', τ, j⟩
    simp only [h, ↓reduceIte] at this
    rw [hκ'']; linarith
  -- block `ℓ`: its pre-activations at `H` have the signs of `A ℓ`, beyond `μ + ν` with
  -- `μ = √(2κ'')`
  have hb : ∀ τ (j : hid ℓ), 2 * κ'' < ((H * θ.read ℓ) τ j) ^ 2 := by
    intro τ j
    have h1 := hκs ℓ le_rfl τ j
    rw [frozenFrom_self] at h1
    exact h1
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = Real.sqrt (2 * κ'') := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (by linarith)
  have hμ2 : μ ^ 2 / 2 = κ'' := by rw [hμ, Real.sq_sqrt (by linarith)]; ring
  have hgp : ∀ τ, ∀ j ∈ A ℓ, 0 < (H * θ.read ℓ) τ j := fun τ j hj =>
    hθ.gate_pos ℓ (H τ) (hH τ) j hj
  have hgn : ∀ τ, ∀ j ∉ A ℓ, (H * θ.read ℓ) τ j < 0 := fun τ j hj =>
    hθ.gate_neg ℓ (H τ) (hH τ) j hj
  have habs : ∀ a : T × hid ℓ, μ < |(H * θ.read ℓ) a.1 a.2| := by
    intro a
    have hpos : 0 < |(H * θ.read ℓ) a.1 a.2| := by
      by_cases hj : a.2 ∈ A ℓ
      · exact abs_pos.2 (hgp a.1 a.2 hj).ne'
      · exact abs_pos.2 (hgn a.1 a.2 hj).ne
    rw [hμ, Real.sqrt_lt' hpos, sq_abs]
    exact hb a.1 a.2
  obtain ⟨μ', hμμ', hμ'⟩ := exists_between_finite_fm _ habs
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = μ' - μ := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; linarith
  have hpos : ∀ τ, ∀ j ∈ A ℓ, μ + ν ≤ (H * θ.read ℓ) τ j := fun τ j hj => by
    have h1 := (hμ' (τ, j)).le
    rw [abs_of_pos (hgp τ j hj)] at h1
    rw [hν]; linarith
  have hneg : ∀ τ, ∀ j ∉ A ℓ, (H * θ.read ℓ) τ j ≤ -(μ + ν) := fun τ j hj => by
    have h1 := (hμ' (τ, j)).le
    rw [abs_of_neg (hgn τ j hj)] at h1
    rw [hν]; linarith
  -- step 3: the frozen block sends `H` to `H'`, with the rows `g°_ℓ(H τ) ∈ C_{ℓ+1}`
  obtain ⟨H', hH'⟩ : ∃ H', H' = qm_fm (aF_fm (A ℓ)) (H * θ.read ℓ) * θ.write ℓ := ⟨_, rfl⟩
  have hH'row : ∀ τ, H' τ = frozenMlp θ ℓ (A ℓ) (H τ) := fun τ => by
    have h1 := frozenMlp_block_apply A θ ℓ H τ
    rw [frozenMlp_f_eq_fm] at h1
    rw [hH']
    exact h1
  have hH'C : ∀ τ, H' τ ∈ C ℓ.succ := fun τ => by
    rw [hH'row]
    exact hθ.frozen_mem ℓ (H τ) (hH τ)
  -- the induction hypothesis at `H'` with the rate `κ''`: the frozen ray from `H' τ` after
  -- `h_{ℓ+1}` is the frozen ray from `H τ`
  obtain ⟨ϱ', hϱ', s₀', hIH⟩ := ih H' hH'C κ'' (fun ℓ' h τ j => by
    rw [hH'row, ← frozenFrom_castSucc_succ_fm θ A ℓ (H τ) ℓ'.castSucc h]
    exact hκs ℓ' (le_trans Fin.castSucc_lt_succ.le h) τ j)
  -- step 4: the frozen network after the block is linear
  obtain ⟨Cf, hCf0, hCf⟩ := frozen_bounds_fm A (θ.toFrozenMlp A) (η.toFrozenMlp A) ℓ.succ
  -- the frozen block is linear: `‖g°(H + U) − H'‖ ≤ Kb ‖U‖`
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ,
      Kb = Fintype.card (hid ℓ) * (Fintype.card d * ‖θ.read ℓ‖) * ‖θ.write ℓ‖ := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  have hgU : ∀ U : Matrix T d ℝ,
      ‖qm_fm (aF_fm (A ℓ)) ((H + U) * θ.read ℓ) * θ.write ℓ - H'‖ ≤ Kb * ‖U‖ := by
    intro U
    rw [hH', Matrix.add_mul, qm_add_fm (aF_add_fm (A ℓ)), Matrix.add_mul, add_sub_cancel_left]
    have h1 : ‖qm_fm (aF_fm (A ℓ)) (U * θ.read ℓ)‖ ≤ Fintype.card d * ‖U‖ * ‖θ.read ℓ‖ :=
      norm_qm_le_fm (by positivity) fun τ j =>
        (abs_aF_le_fm _ _ _).trans (abs_mul_apply_le_fm _ _ _ _)
    refine (norm_mul_le_fm _ _).trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (norm_nonneg _)) (le_of_eq ?_))
    rw [hKb]; ring
  -- the radius `ϱ`
  have hD0 : 0 < (Fintype.card d : ℝ) * ‖θ.read ℓ‖ + 1 := by positivity
  obtain ⟨ϱ, hϱdef⟩ : ∃ ϱ : ℝ,
      ϱ = min (ν / (Fintype.card d * ‖θ.read ℓ‖ + 1)) (ϱ' / 2 / (Kb + 1)) := ⟨_, rfl⟩
  have hϱ : 0 < ϱ := by
    rw [hϱdef]; exact lt_min (div_pos hν0 hD0) (div_pos (half_pos hϱ') (by linarith))
  have hϱW : Fintype.card d * ϱ * ‖θ.read ℓ‖ ≤ ν := by
    have h1 : ϱ ≤ ν / (Fintype.card d * ‖θ.read ℓ‖ + 1) := hϱdef ▸ min_le_left _ _
    rw [le_div_iff₀ hD0] at h1
    nlinarith [norm_nonneg (θ.read ℓ)]
  have hϱδ : ∀ U : Matrix T d ℝ, ‖U‖ ≤ ϱ →
      ‖qm_fm (aF_fm (A ℓ)) ((H + U) * θ.read ℓ) * θ.write ℓ - H'‖ ≤ ϱ' / 2 := by
    intro U hU
    have h1 : ϱ ≤ ϱ' / 2 / (Kb + 1) := hϱdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left hU hKb0
    have h3 := hgU U
    nlinarith
  -- step 2 of the template: the block bounds on `S = {(U, v) : ‖U‖ ≤ ϱ, ‖v‖ ≤ 1}`, at the
  -- rate `μ²/2 = κ''`
  obtain ⟨S, hS⟩ : ∃ S : Set (Matrix T d ℝ × Matrix T d ℝ), S = {i | ‖i.1‖ ≤ ϱ ∧ ‖i.2‖ ≤ 1} :=
    ⟨_, rfl⟩
  have hSm : ∀ i ∈ S, ‖i.1‖ ≤ ϱ ∧ ‖i.2‖ ≤ 1 := fun i hi => by rw [hS] at hi; exact hi
  obtain ⟨hx, hw, hww, hq, hqq⟩ := block_bounds_fm gateFar_gelu (A ℓ) (θ.read ℓ) (η.read ℓ)
    (θ.write ℓ) (η.write ℓ) H hμ0 hpos hneg hϱ.le hϱW S hSm
  rw [hμ2] at hx hww hqq
  -- step 5: the induction hypothesis and the frozen network at the outputs of the two blocks
  obtain ⟨hv1, hv2, hv3⟩ := combine_bounds_fm (S := S) (a := κ'')
    (fun z => suffix (Arch.mlp gelu id hid) 0 θ ℓ.succ z)
    (fun z => suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ z)
    (fun z => fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
      suffix (Arch.mlp gelu id hid) 0 θ' ℓ.succ z) θ η)
    (fun z => fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
      suffix (Arch.frozenMlp A) 0 θ' ℓ.succ z) (θ.toFrozenMlp A) (η.toFrozenMlp A))
    (fun z v => fderiv ℝ (fun h' : Matrix T d ℝ =>
      suffix (Arch.mlp gelu id hid) 0 θ ℓ.succ h') z v)
    (fun z v => fderiv ℝ (fun h' : Matrix T d ℝ =>
      suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ h') z v)
    (fun z a b => (map_sub _ a b).symm)
    (fun t i => qm_fm (fun _ => gelu) ((t • (H + i.1)) * θ.read ℓ) * θ.write ℓ)
    (fun t i => qm_fm (aF_fm (A ℓ)) ((t • (H + i.1)) * θ.read ℓ) * θ.write ℓ)
    (fun t i => dqm_fm (fun _ => geluDeriv) ((t • (H + i.1)) * θ.read ℓ)
      (i.2 * θ.read ℓ) * θ.write ℓ)
    (fun t i => dqm_fm (aF'_fm (A ℓ)) ((t • (H + i.1)) * θ.read ℓ)
      (i.2 * θ.read ℓ) * θ.write ℓ)
    (fun t i => dqm_fm (fun _ => geluDeriv) ((t • (H + i.1)) * θ.read ℓ)
      ((t • (H + i.1)) * η.read ℓ) * θ.write ℓ
        + qm_fm (fun _ => gelu) ((t • (H + i.1)) * θ.read ℓ) * η.write ℓ)
    (fun t i => dqm_fm (aF'_fm (A ℓ)) ((t • (H + i.1)) * θ.read ℓ)
      ((t • (H + i.1)) * η.read ℓ) * θ.write ℓ
        + qm_fm (aF_fm (A ℓ)) ((t • (H + i.1)) * θ.read ℓ) * η.write ℓ)
    hCf0 0 hx hw hww hq hqq (by
      filter_upwards [hx.eventually_le hκ0 (half_pos hϱ'), eventually_ge_atTop (max 1 s₀')]
        with t hxt ht i hi
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have hxi := hxt i hi
      have hUi : ‖i.1‖ ≤ ϱ := (hSm i hi).1
      -- the outputs of the two blocks: `X = t z₁` and `X₀ = t z₂` (the frozen block is linear)
      obtain ⟨X, hX⟩ : ∃ X, X = qm_fm (fun _ => gelu) ((t • (H + i.1)) * θ.read ℓ) * θ.write ℓ :=
        ⟨_, rfl⟩
      obtain ⟨X₀, hX₀⟩ : ∃ X₀,
          X₀ = qm_fm (aF_fm (A ℓ)) ((t • (H + i.1)) * θ.read ℓ) * θ.write ℓ := ⟨_, rfl⟩
      rw [← hX, ← hX₀] at hxi ⊢
      obtain ⟨z₂, hz₂⟩ : ∃ z₂, z₂ = qm_fm (aF_fm (A ℓ)) ((H + i.1) * θ.read ℓ) * θ.write ℓ :=
        ⟨_, rfl⟩
      have hX₀z : X₀ = t • z₂ := by
        rw [hX₀, hz₂, Matrix.smul_mul, qm_smul_fm (aF_mul_fm (A ℓ)), Matrix.smul_mul]
      have hz₂' : ‖z₂ - H'‖ ≤ ϱ' / 2 := by rw [hz₂]; exact hϱδ i.1 hUi
      obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = t⁻¹ • X := ⟨_, rfl⟩
      have hXz : X = t • z₁ := by rw [hz₁, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      have hz₁₂ : ‖z₁ - z₂‖ ≤ ‖X - X₀‖ := by
        have e : z₁ - z₂ = t⁻¹ • (X - X₀) := by
          rw [hz₁, hX₀z, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht1)
      have hz₁H : ‖z₁ - H'‖ ≤ ϱ' := by
        have := norm_sub_le_norm_sub_add_norm_sub z₁ z₂ H'
        linarith
      -- the induction hypothesis at `t` and `U'' = z₁ − H'`
      obtain ⟨i1, i2, i3⟩ := hIH t ((le_max_right _ _).trans ht) (z₁ - H') hz₁H
      rw [add_sub_cancel, ← hXz] at i1 i2 i3
      -- the frozen network between `X₀` and `X`
      obtain ⟨f1, -, -, f4⟩ := hCf X X₀
      simp only [pow_zero, mul_one]
      refine ⟨⟨i1, i2, i3⟩, f1, fun v => ?_, fun v => ?_, f4⟩
      · rw [(hCf v X).2.2.1, (hCf v X₀).2.2.1, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hCf0 (norm_nonneg _)) (norm_nonneg _)
      · rw [(hCf v X₀).2.2.1]
        exact (hCf v X₀).2.1)
  -- absorbing the powers of `t`: `κ < κ''`
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1
    ((hv1.bound hκκ).and ((hv2.bound hκκ).and (hv3.bound hκκ)))
  refine ⟨ϱ, hϱ, s₀, fun s hs U hU => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hs₀ s hs
  have hS0 : (U, (0 : Matrix T d ℝ)) ∈ S := by rw [hS]; exact ⟨hU, by simp⟩
  refine ⟨?_, fun v => ?_, ?_⟩
  · -- the value
    rw [suffix_mlp_castSucc_fm, suffix_frozenMlp_castSucc_fm]
    have h1 := f1 _ hS0
    dsimp only at h1
    exact h1
  · -- the derivative in the hidden state, along `v = ‖v‖ u` with `‖u‖ ≤ 1`
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨u, hu⟩ : ∃ u, u = ‖v‖⁻¹ • v := ⟨_, rfl⟩
    have hvu : v = ‖v‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    have hSu : (U, u) ∈ S := by rw [hS]; exact ⟨hU, hu1⟩
    conv_lhs => rw [hvu, map_smul, map_smul, ← smul_sub, norm_smul, norm_norm]
    rw [fderiv_mlp_castSucc_fm, fderiv_frozenMlp_castSucc_fm, mul_comm ‖v‖]
    have h2 := f2 _ hSu
    dsimp only at h2
    exact mul_le_mul_of_nonneg_right h2 hnv.le
  · -- the derivative in the weights
    rw [fderiv_params_mlp_castSucc_fm, fderiv_params_frozenMlp_castSucc_fm]
    have h3 := f3 _ hS0
    dsimp only at h3
    exact h3

/-- The claim for every `k`, by reverse induction. -/
private theorem farRate_all_fm {C : Fin (L + 1) → Set (d → ℝ)} {A : ∀ ℓ, Finset (hid ℓ)}
    {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ)
    (η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (k : Fin (L + 1)) :
    FarRate_fm C A θ η k := by
  induction k using Fin.reverseInduction with
  | last => exact farRate_last_fm θ η
  | cast ℓ ih => exact farRate_castSucc_fm hθ η ℓ ih

/-- **Lemma 2.1 of the note of 21 December 2026, for real hidden states, with the derivative in
the hidden state.** Let `θ` be good for the cones, let all rows of `H` lie in `C_k`, and let
`2κ` be below the squared slope `(n c_j)²` of every hidden unit `j` of every block `ℓ` after
`h_k`, at the row `n` that block `ℓ` reads along the frozen ray from every row of `H`. There are
`ϱ > 0` and `s₀` such that for `s ≥ s₀` and `‖U‖ ≤ ϱ`, at `h = s (H + U)`, the network after
`h_k` and the frozen network after `h_k`, their derivatives in the hidden state (along `v`, up to
the factor `‖v‖`), and their derivatives in the weights along `η` differ by at most
`e^{−κ s²}`. -/
theorem exists_far_frozenMlp_gelu_rate {C : Fin (L + 1) → Set (d → ℝ)}
    {A : ∀ ℓ, Finset (hid ℓ)} {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (k : Fin (L + 1)) (H : Matrix T d ℝ) (hH : ∀ t, H t ∈ C k)
    (η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (κ : ℝ)
    (hκ : ∀ ℓ : Fin L, k ≤ ℓ.castSucc → ∀ (t : T) (j : hid ℓ),
      2 * κ < (frozenFrom θ A k (H t) ℓ.castSucc ⬝ᵥ (θ.read ℓ)ᵀ j) ^ 2) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ U : Matrix T d ℝ, ‖U‖ ≤ ϱ →
      ‖suffix (Arch.mlp gelu id hid) 0 θ k (s • (H + U))
          - suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k (s • (H + U))‖
        ≤ Real.exp (-(κ * s ^ 2)) ∧
      (∀ v : Matrix T d ℝ,
        ‖fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ k h')
              (s • (H + U)) v
            - fderiv ℝ (fun h' : Matrix T d ℝ =>
                suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k h') (s • (H + U)) v‖
          ≤ Real.exp (-(κ * s ^ 2)) * ‖v‖) ∧
      ‖fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
              suffix (Arch.mlp gelu id hid) 0 θ' k (s • (H + U))) θ η
          - fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
              suffix (Arch.frozenMlp A) 0 θ' k (s • (H + U))) (θ.toFrozenMlp A)
              (η.toFrozenMlp A)‖
        ≤ Real.exp (-(κ * s ^ 2)) := by
  -- the claim `FarRate_fm` for every `k`, by reverse induction on `k`
  exact farRate_all_fm hθ η k H hH κ hκ

end Skips
