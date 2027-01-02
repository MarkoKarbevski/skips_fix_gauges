import MoE.SkiplessNet

/-!
# Weights at which the selections link all experts

The theorems of `MoE/Residual.lean` and `MoE/SkiplessNet.lean` hold for almost all weights at which
the selections that occur cover the experts and, without skips, are connected. Here is the proof
that **there is a nonempty open set of such weights, for networks with and without skips at the same
time** (`exists_open_full`): every expert is selected, and for `k ≥ 2` all experts are linked by
common selections (`MoEKind.Full`).

The idea. Let all tokens have the row `c (r, 1, 0, …, 0)` with `c > 0` and `r` near `2 n + 1/2`. Let
the router have the columns `(x, -x², 0, …, 0)` for the experts `x = 0, 1, …, E - 1`. Then the
logits are

  `c (r x - x²) = c (r/2)² - c (x - r/2)²`,

so the experts nearest to `r/2 ≈ n + 1/4` are selected: first `n`, then `n + 1`. There is no tie.
With suitable weights every layer maps a row of this form to another one with nearly the same `r`.
So the next layers, too, select `n` and `n + 1`, and for `n = 0, 1, …, E - 1` all experts are
linked. This does not change for weights near these.

* `exists_open_gain`: so there is a nonempty open set of weights, for almost all of which the skips
  raise the functional dimension by exactly `L dim 𝔤`, if every expert has at least `d` hidden units
  and `k ≥ 2`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The inputs -/

section Ray

variable {T d : Type}

open Classical in
/-- **The input whose rows are all `c (r, 1, 0, …, 0)`,** with the entries at `i₀` and `i₁`. -/
noncomputable def ray (T : Type) {d : Type} (i₀ i₁ : d) (c r : ℝ) : Matrix T d ℝ := Matrix.of
  fun _ i => c * ((if i = i₀ then r else 0) + if i = i₁ then 1 else 0)

/-- `r` is near `2 n + 1/2`. -/
def Near (n : ℕ) (r : ℝ) : Prop := 2 * (n : ℝ) + 1 / 4 < r ∧ r < 2 * (n : ℝ) + 3 / 4

theorem near_self (n : ℕ) : Near n (2 * (n : ℝ) + 1 / 2) := ⟨by linarith, by linarith⟩

private theorem ray_mul [Fintype d] {m : Type} (i₀ i₁ : d) (c r : ℝ) (M : Matrix d m ℝ) (t : T)
    (j : m) : (ray T i₀ i₁ c r * M) t j = c * (r * M i₀ j + M i₁ j) := by
  classical
  show ∑ i, c * ((if i = i₀ then r else 0) + if i = i₁ then 1 else 0) * M i j = _
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- RMSNorm only changes `c`. -/
private theorem exists_map_ray [Fintype d] {ν : Normalization} (hν : ν.Pos) (i₀ i₁ : d) {c r : ℝ}
    (hc : 0 < c) : ∃ c', 0 < c' ∧ ν.map (ray T i₀ i₁ c r) = ray T i₀ i₁ c' r := by
  cases ν with
  | none => exact ⟨c, hc, rfl⟩
  | rms ε =>
    have hε : 0 < ε := hν
    let u : d → ℝ := ray Unit i₀ i₁ c r ()
    have h1 : 0 ≤ (u ⬝ᵥ u) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)) (Nat.cast_nonneg _)
    have h2 : 0 < Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ) + ε) := Real.sqrt_pos.2 (by linarith)
    exact ⟨(Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ) + ε))⁻¹ * c, mul_pos (inv_pos.2 h2) hc,
      Matrix.ext fun t i => (mul_assoc _ _ _).symm⟩

/-- The sum of two such rows is another one, with a mean of the two numbers `r`. -/
private theorem exists_join_ray (b : Bool) (i₀ i₁ : d) {n : ℕ} {c r c' r' : ℝ} (hc : 0 < c)
    (hr : Near n r) (hc' : 0 < c') (hr' : Near n r') : ∃ c₁ r₁, 0 < c₁ ∧ Near n r₁ ∧
      join b (ray T i₀ i₁ c r) (ray T i₀ i₁ c' r') = ray T i₀ i₁ c₁ r₁ := by
  cases b with
  | false => exact ⟨c', r', hc', hr', rfl⟩
  | true =>
    have h0 : 0 < c + c' := add_pos hc hc'
    refine ⟨c + c', (c * r + c' * r') / (c + c'), h0, ⟨?_, ?_⟩, Matrix.ext fun t i => ?_⟩
    · rw [lt_div_iff₀ h0]
      nlinarith [mul_lt_mul_of_pos_left hr.1 hc, mul_lt_mul_of_pos_left hr'.1 hc']
    · rw [div_lt_iff₀ h0]
      nlinarith [mul_lt_mul_of_pos_left hr.2 hc, mul_lt_mul_of_pos_left hr'.2 hc']
    · classical
      show c * ((if i = i₀ then r else 0) + if i = i₁ then 1 else 0)
        + c' * ((if i = i₀ then r' else 0) + if i = i₁ then 1 else 0)
          = (c + c') * ((if i = i₀ then (c * r + c' * r') / (c + c') else 0)
            + if i = i₁ then 1 else 0)
      split_ifs <;> field_simp <;> ring

open Classical in
/-- The writes of a layer whose units `j` with `a j = 1` write to `i₀`, and those with `b j = 1` to
`i₁`. -/
private noncomputable def steerWrite {w : Type} (i₀ i₁ : d) (a b : w → ℝ) : Matrix w d ℝ :=
  Matrix.of fun j i => a j * (if i = i₀ then 1 else 0) + b j * if i = i₁ then 1 else 0

private theorem mul_steerWrite {w : Type} [Fintype w] (i₀ i₁ : d) {a b : w → ℝ}
    {F : Matrix T w ℝ} {c r : ℝ} (ha : ∀ t, ∑ j, F t j * a j = c * r)
    (hb : ∀ t, ∑ j, F t j * b j = c) : F * steerWrite i₀ i₁ a b = ray T i₀ i₁ c r := by
  classical
  refine Matrix.ext fun t i => ?_
  show ∑ j, F t j * (a j * (if i = i₀ then 1 else 0) + b j * if i = i₁ then 1 else 0)
    = c * ((if i = i₀ then r else 0) + if i = i₁ then 1 else 0)
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, ha t, hb t]
  split_ifs <;> simp

end Ray

/-! ### The selection -/

section Select

variable {X : Type} [Fintype X] {k : ℕ}

/-- **The logits of the experts `x = 0, 1, …`** at a row `c (r, 1, 0, …)` with `r ≈ 2 n + 1/2`: all
are different, the largest one is that of `n`, and the second one that of `n + 1`. -/
private theorem logits_near {n : ℕ} {c r : ℝ} (hc : 0 < c) (hr : Near n r) (p q : ℕ) :
    (p ≠ q → c * (r * p - (p : ℝ) ^ 2) ≠ c * (r * q - (q : ℝ) ^ 2)) ∧
      (p = n → q ≠ n → c * (r * q - (q : ℝ) ^ 2) < c * (r * p - (p : ℝ) ^ 2)) ∧
        (p = n + 1 → q ≠ n → q ≠ n + 1 →
          c * (r * q - (q : ℝ) ^ 2) < c * (r * p - (p : ℝ) ^ 2)) := by
  have h1 : c * (r * p - (p : ℝ) ^ 2) - c * (r * q - (q : ℝ) ^ 2)
      = c * (((p : ℝ) - q) * (r - (p + q))) := by ring
  obtain ⟨h2, h3⟩ := hr
  refine ⟨fun h => ?_, fun hp hq => ?_, fun hp hq hq' => ?_⟩
  · rw [Ne, ← sub_eq_zero, h1]
    refine mul_ne_zero hc.ne' (mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne h)) fun h4 => ?_)
    -- `r` is not an integer
    have h5 : r = ((p + q : ℕ) : ℝ) := by
      push_cast
      linarith
    rcases Nat.lt_or_ge (2 * n) (p + q) with h6 | h6
    · have h7 : ((2 * n + 1 : ℕ) : ℝ) ≤ ((p + q : ℕ) : ℝ) := Nat.cast_le.2 h6
      push_cast at h7 h5
      linarith
    · have h7 : ((p + q : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.2 h6
      push_cast at h7 h5
      linarith
  · rw [← sub_pos, h1]
    refine mul_pos hc ?_
    rcases Nat.lt_or_gt_of_ne hq with h6 | h6
    · have h7 : ((q + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 h6
      push_cast at h7
      rw [hp]
      exact mul_pos (by linarith) (by linarith)
    · have h7 : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 h6
      push_cast at h7
      rw [hp]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [← sub_pos, h1]
    refine mul_pos hc ?_
    have hp' : (p : ℝ) = n + 1 := by rw [hp]; push_cast; ring
    rcases Nat.lt_or_gt_of_ne hq with h6 | h6
    · have h7 : ((q + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 h6
      push_cast at h7
      rw [hp']
      exact mul_pos (by linarith) (by linarith)
    · have h7 : ((n + 2 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (by omega)
      push_cast at h7
      rw [hp']
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- The expert with the largest logit is selected. -/
private theorem mem_sel_of_largest [Nonempty X] (r : TopK X k) (hk : 1 ≤ k) {z : X → ℝ} {x : X}
    (h : ∀ y, y ≠ x → z y < z x) : x ∈ r.sel z := by
  by_contra hx
  have h1 : 0 < (r.sel z).card := by
    rw [r.card_sel]
    exact lt_min hk Fintype.card_pos
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h1
  exact absurd (h y fun h => hx (h ▸ hy)) (not_lt.2 (r.largest z y hy x hx))

/-- For `k ≥ 2` the expert with the second largest logit is selected. -/
private theorem mem_sel_of_second (r : TopK X k) (hk : 2 ≤ k) {z : X → ℝ} {x x' : X}
    (hne : x ≠ x') (h : ∀ y, y ≠ x → y ≠ x' → z y < z x') : x' ∈ r.sel z := by
  classical
  by_contra hx
  have h1 : 1 < (r.sel z).card := by
    rw [r.card_sel]
    exact lt_min hk (Fintype.one_lt_card_iff.2 ⟨x, x', hne⟩)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne h1 x
  exact absurd (h y hyx fun h => hx (h ▸ hy)) (not_lt.2 (r.largest z y hy x' hx))

/-- **Experts of which each is linked to the next one** are all linked. -/
private theorem linked_of_next {𝒮 : Set (Finset X)} (e : X ≃ Fin (Fintype.card X))
    (h : ∀ x y, (e y : ℕ) = e x + 1 → (linked 𝒮) x y) (x y : X) : (linked 𝒮) x y := by
  have h1 : ∀ m : ℕ, ∀ x y, (e y : ℕ) = e x + m → (linked 𝒮) x y := by
    intro m
    induction m with
    | zero =>
      intro x y h2
      have h3 : y = x := e.injective (Fin.ext h2)
      exact h3 ▸ (linked 𝒮).refl x
    | succ m ih =>
      intro x y h2
      have h3 : (e x : ℕ) + m < Fintype.card X := by
        have := (e y).2
        omega
      have h4 := ih x (e.symm ⟨_, h3⟩) (by rw [e.apply_symm_apply])
      refine (linked 𝒮).trans h4 (h _ _ ?_)
      rw [e.apply_symm_apply]
      show (e y : ℕ) = e x + m + 1
      omega
  rcases Nat.le_total (e x : ℕ) (e y) with h2 | h2
  · exact h1 (e y - e x) x y (by omega)
  · exact (linked 𝒮).symm (h1 (e x - e y) y x (by omega))

end Select

/-! ### Weights of one layer -/

section Layers

variable {T d : Type} [Fintype T] [Fintype d]

/-- **What the weights of one layer have to do:** at the inputs with the rows `c_i (r_i, 1, 0, …)`
with `r_i ≈ 2 n_i + 1/2` there is no tie, and the output has rows of the same form, with the same
`n_i`. If all numbers `n < N` occur among the `n_i`, the patterns have the property `P`. -/
private def Steers (s : Routed T d) (N : ℕ) (P : Set s.Pat → Prop) (i₀ i₁ : d) : Prop :=
  ∀ (ι : Type) [Finite ι] (n : ι → ℕ) (c r : ι → ℝ), (∀ i, 0 < c i) → (∀ i, Near (n i) (r i)) →
    ∃ w : s.Wt, (∀ i, s.calm w.1 (ray T i₀ i₁ (c i) (r i))) ∧
      (∀ i, ∃ c' r', 0 < c' ∧ Near (n i) r' ∧
        s.out w (ray T i₀ i₁ (c i) (r i)) = ray T i₀ i₁ c' r') ∧
      ∀ 𝒬 : Set s.Pat, (∀ m < N, ∃ i, n i = m ∧ s.route w.1 (ray T i₀ i₁ (c i) (r i)) ∈ 𝒬) → P 𝒬

omit [Fintype T] [Fintype d] in
/-- **A layer with two units** that compute `c' r'` and `c'`. -/
private theorem steers_ordinary {s : LayerSpec T d} {P : Set Unit → Prop} (hP : ∀ 𝒬, P 𝒬)
    {i₀ i₁ : d} (k₀ k₁ : s.w)
    (h : ∀ (ι : Type) [Finite ι] (n : ι → ℕ) (c r : ι → ℝ), (∀ i, 0 < c i) →
      (∀ i, Near (n i) (r i)) → ∃ R : s.In, ∀ i, ∃ c' r', 0 < c' ∧ Near (n i) r' ∧
        ∀ t, s.f R (ray T i₀ i₁ (c i) (r i)) t k₀ = c' * r' ∧
          s.f R (ray T i₀ i₁ (c i) (r i)) t k₁ = c') :
    Steers (MoE.ordinary s) 0 P i₀ i₁ := by
  classical
  intro ι _ n c r hc hr
  obtain ⟨R, hR⟩ := h ι n c r hc hr
  refine ⟨(R, steerWrite i₀ i₁ (fun k => if k = k₀ then 1 else 0) fun k => if k = k₁ then 1 else 0),
    fun _ => trivial, fun i => ?_, fun 𝒬 _ => hP 𝒬⟩
  obtain ⟨c', r', h1, h2, h3⟩ := hR i
  -- the sum over the units has one term
  have h4 : ∀ (F : s.w → ℝ) (k : s.w), ∑ j, F j * (if j = k then 1 else 0) = F k := fun F k => by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact ⟨c', r', h1, h2, mul_steerWrite i₀ i₁ (fun t => (h4 _ k₀).trans (h3 t).1)
    fun t => (h4 _ k₁).trans (h3 t).2⟩

/-- Two different units. -/
private theorem exists_two {w : Type} [Fintype w] (h : 2 ≤ Fintype.card w) :
    ∃ k₀ k₁ : w, k₀ ≠ k₁ := Fintype.exists_pair_of_one_lt_card h

private theorem silu_pos' {z : ℝ} (hz : 0 < z) : 0 < Skips.silu z :=
  div_pos hz (add_pos one_pos (Real.exp_pos _))

private theorem gelu_pos' {z : ℝ} (hz : 0 < z) : 0 < Skips.gelu z :=
  mul_pos hz (Skips.gaussCdf_pos z)

omit [Fintype T] in
/-- **SwiGLU and GeGLU layers:** the units `σ(v_1) v_0` and `σ(v_1) v_1`. -/
private theorem steers_gated {σ : ℝ → ℝ} (hσ : ∀ z, 0 < z → 0 < σ z) {hid : Type} [Fintype hid]
    {P : Set Unit → Prop} (hP : ∀ 𝒬, P 𝒬) {i₀ i₁ : d} (hi : i₀ ≠ i₁)
    (h2 : 2 ≤ Fintype.card hid) : Steers (MoE.ordinary (gatedLayer T d σ hid)) 0 P i₀ i₁ := by
  classical
  obtain ⟨k₀, k₁, hk⟩ := exists_two h2
  let G : Matrix d hid ℝ := Matrix.of fun i _ => if i = i₁ then 1 else 0
  let E : Matrix d hid ℝ := Matrix.of fun i k =>
    if k = k₀ then (if i = i₀ then 1 else 0) else if i = i₁ then 1 else 0
  have h3 : ∀ c r t k, (ray T i₀ i₁ c r * G) t k = c := fun c r t k => by
    rw [ray_mul]
    simp only [G, Matrix.of_apply, ite_true, hi, ite_false]
    ring
  have h4 : ∀ c r t, (ray T i₀ i₁ c r * E) t k₀ = c * r := fun c r t => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, ite_true, hi.symm, ite_false]
    ring
  have h5 : ∀ c r t, (ray T i₀ i₁ c r * E) t k₁ = c := fun c r t => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, ite_true, hi, hk.symm, ite_false]
    ring
  refine steers_ordinary hP (s := gatedLayer T d σ hid) k₀ k₁ fun ι _ n c r hc hr => ⟨(G, E),
    fun i => ⟨σ (c i) * c i, r i, mul_pos (hσ _ (hc i)) (hc i), hr i, fun t => ⟨?_, ?_⟩⟩⟩
  · show σ ((ray T i₀ i₁ (c i) (r i) * G) t k₀) * (ray T i₀ i₁ (c i) (r i) * E) t k₀ = _
    rw [h3, h4, mul_assoc]
  · show σ ((ray T i₀ i₁ (c i) (r i) * G) t k₁) * (ray T i₀ i₁ (c i) (r i) * E) t k₁ = _
    rw [h3, h5]

omit [Fintype T] in
/-- **tanh and GELU layers:** the units `σ(δ v_0)` and `σ(δ v_1)` with a small `δ > 0`, as
`σ(δ x) / σ(δ y) → x / y`. -/
private theorem steers_mlp {σ : ℝ → ℝ} (hσ : ∀ z, 0 < z → 0 < σ z) {σ' : ℝ} (hσ' : σ' ≠ 0)
    (h0 : σ 0 = 0) (hd : HasDerivAt σ σ' 0) {hid : Type} [Fintype hid]
    {P : Set Unit → Prop} (hP : ∀ 𝒬, P 𝒬) {i₀ i₁ : d} (hi : i₀ ≠ i₁)
    (h2 : 2 ≤ Fintype.card hid) : Steers (MoE.ordinary (mlpLayer T d σ hid)) 0 P i₀ i₁ := by
  classical
  obtain ⟨k₀, k₁, hk⟩ := exists_two h2
  refine steers_ordinary hP (s := mlpLayer T d σ hid) k₀ k₁ fun ι _ n c r hc hr => ?_
  -- the quotients `σ(δ x)/δ` converge
  have h3 : ∀ x : ℝ, Tendsto (fun δ : ℝ => δ⁻¹ * σ (δ * x)) (𝓝[>] 0) (𝓝 (σ' * x)) := by
    intro x
    have h4 : HasDerivAt (fun δ : ℝ => σ (δ * x)) (σ' * x) 0 :=
      HasDerivAt.comp_of_eq (0 : ℝ) hd (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const x)
        (zero_mul x).symm
    have h5 := h4.tendsto_slope_zero_right
    simpa only [zero_add, zero_mul, h0, sub_zero, smul_eq_mul] using h5
  have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ i : ι,
      Near (n i) (σ (δ * (c i * r i)) / σ (δ * c i)) := by
    refine (eventually_mem_nhdsWithin).and (eventually_all.2 fun i => ?_)
    have h5 : Tendsto (fun δ : ℝ => σ (δ * (c i * r i)) / σ (δ * c i)) (𝓝[>] 0) (𝓝 (r i)) := by
      have h6 := (h3 (c i * r i)).div (h3 (c i)) (mul_ne_zero hσ' (hc i).ne')
      have h7 : σ' * (c i * r i) / (σ' * c i) = r i := by
        have := (hc i).ne'
        field_simp
      rw [h7] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with δ hδ
      have hδ' : (0 : ℝ) < δ := hδ
      show δ⁻¹ * σ (δ * (c i * r i)) / (δ⁻¹ * σ (δ * c i)) = _
      rw [mul_div_mul_left _ _ (inv_ne_zero hδ'.ne')]
    exact (h5.eventually_const_lt (hr i).1).and (h5.eventually_lt_const (hr i).2)
  obtain ⟨δ, hδ, h5⟩ := h4.exists
  let G : Matrix d hid ℝ := Matrix.of fun i k =>
    if k = k₀ then (if i = i₀ then δ else 0) else if i = i₁ then δ else 0
  refine ⟨G, fun i => ⟨σ (δ * c i), _, hσ _ (mul_pos hδ (hc i)), h5 i, fun t => ⟨?_, ?_⟩⟩⟩
  · show σ ((ray T i₀ i₁ (c i) (r i) * G) t k₀) = _
    rw [ray_mul, mul_div_cancel₀ _ (hσ _ (mul_pos hδ (hc i))).ne']
    simp only [G, Matrix.of_apply, ite_true, hi.symm, ite_false]
    ring_nf
  · show σ ((ray T i₀ i₁ (c i) (r i) * G) t k₁) = _
    rw [ray_mul]
    simp only [G, Matrix.of_apply, ite_true, hi, hk.symm, ite_false]
    ring_nf

/-- **Attention layers:** with the values `v_0` and `v_1`, and queries and keys `0`, as the weights
of the softmax have the sum `1`. -/
private theorem steers_attention {sees : T → T → Prop} [DecidableRel sees] (hrefl : ∀ t, sees t t)
    {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}
    {P : Set Unit → Prop} (hP : ∀ 𝒬, P 𝒬) {i₀ i₁ : d} (hi : i₀ ≠ i₁)
    (h2 : 2 ≤ Fintype.card (H × dh)) :
    Steers (MoE.ordinary (attentionLayer d sees H dh K b)) 0 P i₀ i₁ := by
  classical
  obtain ⟨k₀, k₁, hk⟩ := exists_two h2
  have hsum : ∀ (Z : Matrix T T ℝ) (t : T), ∑ s, Skips.attnWeights sees Z t s = 1 := by
    intro Z t
    have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 :=
      Finset.sum_pos' (fun s' _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ _, by simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
    have h1 : ∀ s, Skips.attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
        / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
      intro s
      simp only [Skips.attnWeights, Matrix.of_apply]
      split_ifs
      · rfl
      · rw [zero_div]
    simp only [h1, ← Finset.sum_div, div_self hS.ne']
  let E : H → Matrix d dh ℝ := fun h => Matrix.of fun i a =>
    if (h, a) = k₀ then (if i = i₀ then 1 else 0) else if i = i₁ then 1 else 0
  have h4 : ∀ c r t, (ray T i₀ i₁ c r * E k₀.1) t k₀.2 = c * r := fun c r t => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, Prod.mk.eta, ite_true, hi.symm, ite_false]
    ring
  have h5 : ∀ c r t, (ray T i₀ i₁ c r * E k₁.1) t k₁.2 = c := fun c r t => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, Prod.mk.eta, ite_true, hi, hk.symm, ite_false]
    ring
  refine steers_ordinary hP (s := attentionLayer d sees H dh K b) k₀ k₁ fun ι _ n c r hc hr =>
    ⟨(0, 0, E), fun i => ⟨c i, r i, hc i, hr i, fun t => ⟨?_, ?_⟩⟩⟩
  · show ∑ s, Skips.attnWeights sees _ t s * (ray T i₀ i₁ (c i) (r i) * E k₀.1) s k₀.2 = _
    simp only [h4, ← Finset.sum_mul, hsum, one_mul]
  · show ∑ s, Skips.attnWeights sees _ t s * (ray T i₀ i₁ (c i) (r i) * E k₁.1) s k₁.2 = _
    simp only [h5, ← Finset.sum_mul, hsum, one_mul]

/-- The gates of the selected experts are positive. -/
private theorem Rule.gate_pos {X : Type} [Fintype X] (ρ : Rule) {S : Finset X} {x : X} (hx : x ∈ S)
    (z : X → ℝ) : 0 < (ρ.gating X).p S z x := by
  cases ρ
  · show 0 < normGate Real.exp S S z x
    rw [normGate_of_mem hx]
    exact div_pos (Real.exp_pos _) (sum_weights_pos Real.exp_pos subset_rfl hx z)
  · show 0 < normGate Real.exp Finset.univ S z x
    rw [normGate_of_mem hx]
    exact div_pos (Real.exp_pos _) (sum_weights_pos Real.exp_pos (Finset.subset_univ S) hx z)
  · show 0 < normGate Real.sigmoid S S z x
    rw [normGate_of_mem hx]
    exact div_pos (Real.sigmoid_pos _) (sum_weights_pos Real.sigmoid_pos subset_rfl hx z)

/-- **All experts are in use:** every expert is selected, and for `k ≥ 2` all experts are linked by
common selections. -/
def FullSelections {X : Type} [Fintype X] (k : ℕ) (𝒮 : Set (Finset X)) : Prop :=
  (∀ x, ∃ S ∈ 𝒮, x ∈ S) ∧ (2 ≤ k ∨ Fintype.card X ≤ 1 → ∀ x y, (linked 𝒮) x y)

/-- **Mixtures of experts** with the router of the header, in which every expert has the units
`σ(v_1) v_0` and `σ(v_1) v_1`. -/
private theorem steers_experts [Nonempty T] (ρ : Rule) {X J : Type} [Fintype X] [Fintype J]
    [Nonempty X] {k : ℕ} (hk : 1 ≤ k) (r : TopK X k) {ex : J → X} (h2 : ∀ x, 2 ≤ units ex x)
    {i₀ i₁ : d} (hi : i₀ ≠ i₁) :
    Steers (topkMoE T d .silu (ρ.gating X) r ex) (Fintype.card X)
      (fun 𝒬 => FullSelections k (selected (T := T) 𝒬)) i₀ i₁ := by
  classical
  -- two units of every expert
  have h3 : ∀ x, ∃ j₀ j₁, ex j₀ = x ∧ ex j₁ = x ∧ j₀ ≠ j₁ := by
    intro x
    have h4 := h2 x
    unfold units at h4
    obtain ⟨j₀, h5, j₁, h6, h7⟩ := Finset.one_lt_card.1 h4
    exact ⟨j₀, j₁, (Finset.mem_filter.1 h5).2, (Finset.mem_filter.1 h6).2, h7⟩
  choose j₀ j₁ hj₀ hj₁ hj using h3
  let e := Fintype.equivFin X
  let R : Matrix d X ℝ := Matrix.of fun i x =>
    if i = i₀ then ((e x : ℕ) : ℝ) else if i = i₁ then -((e x : ℕ) : ℝ) ^ 2 else 0
  let G : Matrix d J ℝ := Matrix.of fun i _ => if i = i₁ then 1 else 0
  let E : Matrix d J ℝ := Matrix.of fun i j =>
    if j = j₀ (ex j) then (if i = i₀ then 1 else 0) else if i = i₁ then 1 else 0
  have hR : ∀ c r t x, (ray T i₀ i₁ c r * R) t x
      = c * (r * ((e x : ℕ) : ℝ) - ((e x : ℕ) : ℝ) ^ 2) := fun c r t x => by
    rw [ray_mul]
    simp only [R, Matrix.of_apply, ite_true, hi.symm, ite_false]
    ring
  have hG : ∀ c r t j, (ray T i₀ i₁ c r * G) t j = c := fun c r t j => by
    rw [ray_mul]
    simp only [G, Matrix.of_apply, ite_true, hi, ite_false]
    ring
  have hE₀ : ∀ c r t x, (ray T i₀ i₁ c r * E) t (j₀ x) = c * r := fun c r t x => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, hj₀, ite_true, hi.symm, ite_false]
    ring
  have hE₁ : ∀ c r t x, (ray T i₀ i₁ c r * E) t (j₁ x) = c := fun c r t x => by
    rw [ray_mul]
    simp only [E, Matrix.of_apply, hj₁, ite_true, hi, (hj x).symm, ite_false]
    ring
  intro ι _ n c r' hc hr
  -- the selections
  have hinj : ∀ x y, x ≠ y → (e x : ℕ) ≠ e y := fun x y h h' => h (e.injective (Fin.ext h'))
  have hties : ∀ i t, r.NoTie ((ray T i₀ i₁ (c i) (r' i) * R) t) := by
    intro i t x hx y hy
    refine lt_of_le_of_ne (r.largest _ x hx y hy) ?_
    rw [hR, hR]
    exact (logits_near (hc i) (hr i) (e y) (e x)).1 (hinj y x fun h => hy (h ▸ hx))
  have hfirst : ∀ i t x, (e x : ℕ) = n i → x ∈ r.sel ((ray T i₀ i₁ (c i) (r' i) * R) t) := by
    intro i t x hx
    refine mem_sel_of_largest r hk fun y hy => ?_
    rw [hR, hR]
    exact (logits_near (hc i) (hr i) (e x) (e y)).2.1 hx fun h => hinj y x hy (h.trans hx.symm)
  have hsecond : ∀ i t x, 2 ≤ k → (e x : ℕ) = n i + 1 →
      x ∈ r.sel ((ray T i₀ i₁ (c i) (r' i) * R) t) := by
    intro i t x hk2 hx
    have h4 : n i < Fintype.card X := by
      have := (e x).2
      omega
    have h5 : (e (e.symm ⟨n i, h4⟩) : ℕ) = n i := by rw [e.apply_symm_apply]
    refine mem_sel_of_second r hk2 (x := e.symm ⟨n i, h4⟩) (fun h => ?_) fun y hy hy' => ?_
    · rw [h] at h5
      omega
    · rw [hR, hR]
      exact (logits_near (hc i) (hr i) (e x) (e y)).2.2 hx
        (fun h => hinj y _ hy (h.trans h5.symm)) fun h => hinj y x hy' (h.trans hx.symm)
  refine ⟨((R, (G, E)), steerWrite i₀ i₁ (fun j => if j = j₀ (ex j) then 1 else 0)
    fun j => if j = j₁ (ex j) then 1 else 0), hties, fun i => ?_, fun 𝒬 h𝒬 => ?_⟩
  · -- the output
    obtain ⟨t₀⟩ := id ‹Nonempty T›
    let z : X → ℝ := fun x => c i * (r' i * ((e x : ℕ) : ℝ) - ((e x : ℕ) : ℝ) ^ 2)
    have hz : ∀ t, (ray T i₀ i₁ (c i) (r' i) * R) t = z := fun t => funext fun x => hR _ _ t x
    let p : X → ℝ := (ρ.gating X).p (r.sel z) z
    have hp : 0 < ∑ x, p x := by
      have h4 : 0 < (r.sel z).card := by
        rw [r.card_sel]
        exact lt_min hk Fintype.card_pos
      obtain ⟨x, hx⟩ := Finset.card_pos.1 h4
      refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ x, ρ.gate_pos hx z⟩
      by_cases hy : y ∈ r.sel z
      · exact (ρ.gate_pos hy z).le
      · exact ((ρ.gating X).zero_off _ z y hy).ge
    have hF : ∀ t j, (topkMoE T d .silu (ρ.gating X) r ex).f
        ((topkMoE T d .silu (ρ.gating X) r ex).route (R, (G, E)) (ray T i₀ i₁ (c i) (r' i)))
          (R, (G, E)) (ray T i₀ i₁ (c i) (r' i)) t j
        = p (ex j) * (Skips.silu (c i) * (ray T i₀ i₁ (c i) (r' i) * E) t j) := by
      intro t j
      show (ρ.gating X).p (r.sel ((ray T i₀ i₁ (c i) (r' i) * R) t))
        ((ray T i₀ i₁ (c i) (r' i) * R) t) (ex j) * (Skips.silu ((ray T i₀ i₁ (c i) (r' i) * G) t j)
          * (ray T i₀ i₁ (c i) (r' i) * E) t j) = _
      rw [hz]
      have h4 : (ray T i₀ i₁ (c i) (r' i) * G) t j = c i := hG _ _ t j
      exact congrArg (fun y => p (ex j) * (Skips.silu y * _)) h4
    -- a sum over one unit for every expert
    have hsum : ∀ (f : J → ℝ) (u : X → J), (∀ x, ex (u x) = x) →
        ∑ j, f j * (if j = u (ex j) then 1 else 0) = ∑ x, f (u x) := by
      intro f u hu
      have h4 : ∀ j, f j * (if j = u (ex j) then 1 else 0)
          = ∑ x, if j = u x then f (u x) else 0 := by
        intro j
        by_cases h : j = u (ex j)
        · rw [Finset.sum_eq_single (ex j) (fun x _ hx => ite_eq_right fun h' => hx (by
            rw [h', hu])) fun h' => absurd (Finset.mem_univ _) h', ite_eq_left h, ite_eq_left h,
            mul_one, ← h]
        · rw [ite_eq_right h, mul_zero]
          exact (Finset.sum_eq_zero fun x _ => ite_eq_right fun h' => h (by rw [h', hu])).symm
      simp only [h4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (u x) fun _ => f (u x)]
      exact ite_eq_left (Finset.mem_univ _)
    refine ⟨(∑ x, p x) * (Skips.silu (c i) * c i), r' i,
      mul_pos hp (mul_pos (silu_pos' (hc i)) (hc i)), hr i,
        mul_steerWrite i₀ i₁ (fun t => ?_) fun t => ?_⟩
    · refine ((hsum _ j₀ hj₀).trans (Finset.sum_congr rfl fun x _ => (hF t (j₀ x)).trans
        (by rw [hj₀, hE₀]))).trans ?_
      rw [← Finset.sum_mul]
      ring
    · refine ((hsum _ j₁ hj₁).trans (Finset.sum_congr rfl fun x _ => (hF t (j₁ x)).trans
        (by rw [hj₁, hE₁]))).trans ?_
      rw [← Finset.sum_mul]
  · -- the experts are linked
    obtain ⟨t₀⟩ := id ‹Nonempty T›
    have h4 : ∀ x : X, ∃ S ∈ selected (T := T) 𝒬, x ∈ S ∧
        (2 ≤ k → ∀ y, (e y : ℕ) = e x + 1 → y ∈ S) := by
      intro x
      obtain ⟨i, hi, hi'⟩ := h𝒬 (e x) (e x).2
      exact ⟨_, ⟨_, hi', t₀, rfl⟩, hfirst i t₀ x hi.symm, fun hk2 y hy =>
        hsecond i t₀ y hk2 (by rw [hi]; exact hy)⟩
    refine ⟨fun x => ?_, fun h5 x y => ?_⟩
    · obtain ⟨S, hS, hx, -⟩ := h4 x
      exact ⟨S, hS, hx⟩
    · rcases h5 with h5 | h5
      · refine linked_of_next e (fun x y hxy => ?_) x y
        obtain ⟨S, hS, hx, hy⟩ := h4 x
        exact .rel _ _ ⟨S, hS, hx, hy h5 y hxy⟩
      · have h6 : x = y := Fintype.card_le_one_iff.1 h5 x y
        exact h6 ▸ (linked _).refl x

end Layers

/-! ### All layers -/

namespace MoEKind

variable {T : Type} [Fintype T]

/-- **Every expert has at least two hidden units.** -/
def Paired : MoEKind T → Prop
  | ordinary _ => True
  | experts _ _ _ _ _ ex => ∀ x, 2 ≤ units ex x

/-- **All experts are in use** (see `FullSelections`). -/
def Full (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → Prop
  | ordinary _, _ => True
  | experts _ _ _ k _ _, 𝒬 => FullSelections k (selected (T := T) 𝒬)

/-- The number of experts, and `0` for an ordinary layer. -/
private def size : MoEKind T → ℕ
  | ordinary _ => 0
  | @experts _ _ X _ _ _ _ _ _ => Fintype.card X

private theorem steers [Nonempty T] {d : Type} [Fintype d] (κ : MoEKind T)
    (hd : 2 ≤ Fintype.card d) {t : T} (h : κ.SkiplessScope d t) (h2 : κ.Paired) {i₀ i₁ : d}
    (hi : i₀ ≠ i₁) : Steers (κ.routed d) κ.size (κ.Full d) i₀ i₁ := by
  have hP : ∀ 𝒬 : Set Unit, (fun _ => True) 𝒬 := fun _ => trivial
  cases κ with
  | ordinary κ =>
    obtain ⟨h, hs⟩ := h
    cases κ with
    | attention sees H dh K b Rot =>
      refine steers_attention hs hP hi ?_
      rw [Fintype.card_prod]
      exact hd.trans h.2.1
    | tanh hid =>
      refine steers_mlp (σ := Real.tanh) (σ' := 1) (fun z hz => ?_) one_ne_zero Real.tanh_zero ?_ hP
        hi (hd.trans h)
      · rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.2 hz) (Real.cosh_pos z)
      · simpa using Skips.hasDerivAt_tanh 0
    | gelu hid =>
      refine steers_mlp (σ := Skips.gelu) (fun z hz => gelu_pos' hz) (Skips.gaussCdf_pos 0).ne'
        (zero_mul _) ?_ hP hi (hd.trans h)
      simpa using Skips.hasDerivAt_gelu 0
    | swiglu hid => exact steers_gated (fun z hz => silu_pos' hz) hP hi (hd.trans h)
    | geglu hid => exact steers_gated (fun z hz => gelu_pos' hz) hP hi (hd.trans h)
    | mla => exact hs.elim
    | mlaDirect => exact hs.elim
  | experts ρ X J k r ex =>
    have : Nonempty X := h.1
    exact steers_experts ρ h.2.2.1 r h2 hi

end MoEKind

/-! ### The network -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **There is a nonempty open set of weights at which all experts are in use,** in all layers, both
in the network with skips (`b = true`) and in the network without skips (`b = false`) with these
weights. -/
theorem exists_open_full (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t) (h2 : ∀ ℓ, (κ ℓ).Paired) :
    ∃ U : Set (NetParams d dIn dOut (RoutedWts (moeLayers d κ))), IsOpen U ∧ U.Nonempty ∧
      ∀ θ ∈ U, ∀ b ℓ, (κ ℓ).Full d (seen b (moeLayers d κ) χ θ ℓ) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card hd
  -- one input for every number `n < N`, for each of the two networks
  let N : ℕ := Finset.univ.sup fun ℓ => (κ ℓ).size
  have hN : ∀ ℓ, (κ ℓ).size ≤ N := fun ℓ => Finset.le_sup (f := fun ℓ => (κ ℓ).size)
    (Finset.mem_univ ℓ)
  let ι : Type := Fin N × Bool
  let St : Type := {st : ι → ℝ × ℝ // ∀ i, 0 < (st i).1 ∧ Near i.1 (st i).2}
  let row : St → ι → Matrix T d ℝ := fun st i => ray T i₀ i₁ (st.1 i).1 (st.1 i).2
  -- one layer
  have step : ∀ (ℓ : Fin L) (st : St), ∃ (w : ((κ ℓ).routed d).Wt) (st' : St),
      (∀ i, ((κ ℓ).routed d).calm w.1 (χ.map ℓ.castSucc (row st i))) ∧
        (∀ i, join i.2 (row st i) (((κ ℓ).routed d).out w (χ.map ℓ.castSucc (row st i)))
          = row st' i) ∧
          ∀ 𝒬, (∀ m < (κ ℓ).size, ∃ i : ι, (i.1 : ℕ) = m ∧
            ((κ ℓ).routed d).route w.1 (χ.map ℓ.castSucc (row st i)) ∈ 𝒬) → (κ ℓ).Full d 𝒬 := by
    intro ℓ st
    choose c hc hcr using fun i =>
      exists_map_ray (T := T) (hχ ℓ.castSucc) i₀ i₁ (r := (st.1 i).2) (st.2 i).1
    have hcr' : ∀ i, χ.map ℓ.castSucc (row st i) = ray T i₀ i₁ (c i) (st.1 i).2 := hcr
    obtain ⟨w, h3, h4, h5⟩ := (κ ℓ).steers hd (hκ ℓ) (h2 ℓ) hi ι (fun i => i.1) c
      (fun i => (st.1 i).2) hc fun i => (st.2 i).2
    choose c' r' hc' hr' hout using h4
    choose c₁ r₁ hc₁ hr₁ hj using fun i : ι =>
      exists_join_ray (T := T) i.2 i₀ i₁ (st.2 i).1 (st.2 i).2 (hc' i) (hr' i)
    refine ⟨w, ⟨fun i => (c₁ i, r₁ i), fun i => ⟨hc₁ i, hr₁ i⟩⟩, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hcr']
      exact h3 i
    · rw [hcr', hout]
      exact hj i
    · simp only [hcr']
      exact h5
  choose w next hcalm hnext hfull using step
  -- the numbers of all hidden states
  let st₀ : St := ⟨fun i => (1, 2 * ((i.1 : ℕ) : ℝ) + 1 / 2), fun i => ⟨one_pos, near_self _⟩⟩
  let states : Fin (L + 1) → St := Fin.induction st₀ fun ℓ st => next ℓ st
  -- the embedding has the rows `e_j`
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hIn
  let E : Matrix dIn d ℝ := Matrix.of fun a j => if f j = a then 1 else 0
  let x : ι → Matrix T dIn ℝ := fun i =>
    Matrix.of fun t a => ∑ j, if f j = a then row st₀ i t j else 0
  have hxE : ∀ i, x i * E = row st₀ i := by
    intro i
    refine Matrix.ext fun t j => ?_
    show ∑ a, x i t a * (if f j = a then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    show (∑ j', if f j' = f j then row st₀ i t j' else 0) = _
    simp only [f.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let θ₀ : NetParams d dIn dOut (RoutedWts (moeLayers d κ)) :=
    (E, fun ℓ => w ℓ (states ℓ.castSucc), 0)
  have hhid : ∀ (i : ι) (ℓ : Fin (L + 1)),
      routedHidden i.2 (moeLayers d κ) χ θ₀ (x i) ℓ = row (states ℓ) i := by
    intro i ℓ
    induction ℓ using Fin.induction with
    | zero =>
      rw [routedHidden, netHidden_zero]
      exact hxE i
    | succ ℓ ih =>
      have h3 : routedHidden i.2 (moeLayers d κ) χ θ₀ (x i) ℓ.succ
          = join i.2 (routedHidden i.2 (moeLayers d κ) χ θ₀ (x i) ℓ.castSucc)
            (((κ ℓ).routed d).out (w ℓ (states ℓ.castSucc)) (χ.map ℓ.castSucc
              (routedHidden i.2 (moeLayers d κ) χ θ₀ (x i) ℓ.castSucc))) :=
        netHidden_succ _ _ _ _ _
      rw [h3, ih, hnext]
      have h4 : states ℓ.succ = next ℓ (states ℓ.castSucc) := Fin.induction_succ _ _ _
      rw [h4]
  have hadm : ∀ i : ι, Admissible i.2 (moeLayers d κ) χ θ₀ (x i) := by
    intro i ℓ
    rw [layerInput, hhid]
    exact hcalm ℓ (states ℓ.castSucc) i
  -- near these weights nothing changes
  have hev : ∀ᶠ θ in 𝓝 θ₀, ∀ i : ι, Admissible i.2 (moeLayers d κ) χ θ (x i) ∧
      patternAt i.2 (moeLayers d κ) χ θ (x i) = patternAt i.2 (moeLayers d κ) χ θ₀ (x i) := by
    refine eventually_all.2 fun i => ?_
    have h3 := eventually_fixed (s := moeLayers d κ) (χ := χ) (b := i.2)
      (fun ℓ => ((κ ℓ).good hd (hκ ℓ).scope).analytic)
        (fun ℓ => ((κ ℓ).good hd (hκ ℓ).scope).calm_nhds) hχ (hadm i)
    have h4 : Tendsto (fun θ : NetParams d dIn dOut (RoutedWts (moeLayers d κ)) => (θ, x i))
        (𝓝 θ₀) (𝓝 (θ₀, x i)) := (continuous_id.prodMk continuous_const).tendsto θ₀
    filter_upwards [h4.eventually h3] with θ hθ
    exact ⟨hθ.1, hθ.2.1⟩
  obtain ⟨U, hU, hUo, hθ₀⟩ := eventually_nhds_iff.1 hev
  refine ⟨U, hUo, ⟨θ₀, hθ₀⟩, fun θ hθ b ℓ => hfull ℓ (states ℓ.castSucc) _ fun m hm => ?_⟩
  let i : ι := (⟨m, hm.trans_le (hN ℓ)⟩, b)
  have h3 : patternAt i.2 (moeLayers d κ) χ θ (x i) ℓ
      = patternAt i.2 (moeLayers d κ) χ θ₀ (x i) ℓ := congrFun (hU θ hθ i).2 ℓ
  refine ⟨i, rfl, x i, (hU θ hθ i).1, h3.trans ?_⟩
  rw [patternAt, layerInput, hhid]

/-! ### The gain of the skips -/

namespace MoEKind

variable {T : Type} [Fintype T] {d : Type} [Fintype d]

/-- **Wide experts:** every token uses at least two experts, and every expert has at least `d`
hidden units. -/
def Wide (d : Type) [Fintype d] : MoEKind T → Prop
  | ordinary _ => True
  | experts _ _ _ k _ ex => 2 ≤ k ∧ ∀ x, Fintype.card d ≤ units ex x

omit [Fintype T] in
private theorem Wide.paired {κ : MoEKind T} (h : κ.Wide d) (hd : 2 ≤ Fintype.card d) :
    κ.Paired := by
  cases κ with
  | ordinary κ => trivial
  | experts ρ X J k r ex => exact fun x => hd.trans (h.2 x)

/-- If all experts are in use, the selections cover them. -/
private theorem Full.covers {κ : MoEKind T} (h : κ.Wide d) {𝒬 : Set (κ.routed d).Pat}
    (hf : κ.Full d 𝒬) : κ.Covers d 𝒬 := by
  cases κ with
  | ordinary κ => trivial
  | experts ρ X J k r ex => exact ⟨hf.1, fun _ => hf.2 (.inl h.1)⟩

/-- If all experts are in use and wide, the selections are connected. -/
private theorem Full.linked {κ : MoEKind T} {t : T} (hs : κ.Scope d t) (h : κ.Wide d)
    {𝒬 : Set (κ.routed d).Pat} (h𝒬 : ∀ π ∈ 𝒬, ∃ R v, (κ.routed d).route R v = π)
    (hf : κ.Full d 𝒬) : κ.Linked d 𝒬 := by
  cases κ with
  | ordinary κ => trivial
  | experts ρ X J k r ex =>
    obtain ⟨⟨x⟩, -, hk, -⟩ := hs
    obtain ⟨_, ⟨σ, hσ, -⟩, -⟩ := hf.1 x
    refine ⟨⟨σ, hσ⟩, connected_of_wide h.2 ?_ (hf.2 (.inl h.1))⟩
    rintro _ ⟨σ, hσ, t', rfl⟩
    obtain ⟨R, v, hR⟩ := h𝒬 σ hσ
    have h4 : σ t' = r.sel ((v * R.1) t') := (congrFun hR t').symm
    rw [h4, ← Finset.card_pos, r.card_sel]
    exact lt_min hk (Fintype.card_pos_iff.2 ⟨x⟩)

end MoEKind

/-- **Skips raise the functional dimension by exactly `L dim 𝔤`,** for networks with wide experts:
there is a nonempty open set of weights, for almost all of which the functional dimension is

* `Params - dim 𝔤 - ∑_ℓ sym_ℓ` with skips, and
* `Params - (L + 1) dim 𝔤 - ∑_ℓ sym_ℓ` without skips,

with `d · shift + |J|` symmetries of a mixture of experts. -/
theorem exists_open_gain (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∃ U : Set (NetParams d dIn dOut (RoutedWts (moeLayers d κ))), IsOpen U ∧ U.Nonempty ∧
      ∀ᵐ θ ∂μ, θ ∈ U →
        funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
            + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
          = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) ∧
        funDimOn (routedFam false (moeLayers d κ) χ) {x | Admissible false (moeLayers d κ) χ θ x} θ
            + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
          = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) ∧
        funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
          = funDimOn (routedFam false (moeLayers d κ) χ)
              {x | Admissible false (moeLayers d κ) χ θ x} θ + L * χ.dim (Fintype.card d) := by
  obtain ⟨U, hUo, hUn, hU⟩ := exists_open_full (dOut := dOut) κ χ hχ hd hIn t hκ
    fun ℓ => (hw ℓ).paired hd
  refine ⟨U, hUo, hUn, ?_⟩
  have hroute : ∀ θ b ℓ, ∀ π ∈ seen (dIn := dIn) (dOut := dOut) b (moeLayers d κ) χ θ ℓ,
      ∃ R v, ((κ ℓ).routed d).route R v = π := by
    rintro θ b ℓ _ ⟨x, -, rfl⟩
    exact ⟨_, _, rfl⟩
  filter_upwards [ae_funDimOn_moe_of_covers κ χ hχ hd hIn hOut t (fun ℓ => (hκ ℓ).scope) μ,
    ae_funDimOn_moe_skipless_of_covers κ χ hχ hd hIn hOut t hκ μ,
    ae_funDimOn_moe_gain κ χ hχ hd hIn hOut t hκ μ] with θ h1 h2 h3 hθ
  have h4 := fun b ℓ => (hU θ hθ b ℓ).covers (hw ℓ)
  have h5 := fun ℓ => (hU θ hθ false ℓ).linked (hκ ℓ).scope (hw ℓ) (hroute θ false ℓ)
  exact ⟨h1 (h4 true), h2 fun ℓ => ⟨h5 ℓ, h4 false ℓ⟩, h3 (h4 true) fun ℓ => ⟨h5 ℓ, h4 false ℓ⟩⟩

end MoE
