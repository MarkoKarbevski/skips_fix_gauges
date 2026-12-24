import SkipsLean.Residual.TanhNetworks
import SkipsLean.Network.Blocks
import SkipsLean.Dimension.Space
import SkipsLean.Generic.Params

/-!
# Residual networks of `tanh` layers are globally identifiable

Paper (extended abstract): Appendix B, "Global form for `tanh` layers": "The residual network
computes `x ↦ x E D + g(x)`, where `g` is a `tanh` network on a directed acyclic graph: the hidden
units of layer `ℓ` read the input through `E W_read^ℓ` and the hidden units of every earlier layer
`k` through `W_write^k W_read^ℓ`, and the output reads the hidden units of layer `k` through
`W_write^k D`. As `g` is bounded, two parameters with the same function have the same `E D` and the
same `g`. […] So the products agree up to these, and as `E` and `D` have rank `d_model`, the factors
agree up to one invertible `G` at all hidden states. Hence two generic parameters with the same
function differ by one change of basis `G` and by permutations and sign flips of hidden units."

No result from the literature is taken as a hypothesis. At generic weights the vectors `E W_read` of
all hidden units, over all layers, are linearly independent over `ℚ`, and the output reads every
hidden unit, so the step from the function `g` to the products is
`TanhNet.isoUpToSigns_of_linearIndependent` (`Residual/TanhNetworks.lean`). "Two generic parameters"
are two elements of a set of full measure. `T` is the set of tokens; the layers act on each token
alone.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Two networks with the same function -/

/-- Helper: a linear function of one variable that is bounded is zero. -/
private theorem eq_zero_of_bounded_gtr {v K : ℝ} (h : ∀ t : ℝ, |t * v| ≤ K) : v = 0 := by
  by_contra hv
  have h1 := h ((K + 1) / v)
  rw [div_mul_cancel₀ _ hv] at h1
  linarith [le_abs_self (K + 1)]

/-- Helper: the function of a `tanh` network is bounded. -/
private theorem abs_output_le_gtr {I U : Type} {n : ℕ} [Fintype I] [Fintype U] (N : TanhNet I n U)
    {φ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (t : I → ℝ) (r : Fin n) :
    |N.output φ t r| ≤ |N.c r| + ∑ w, |N.out w r| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun w _ => ?_)))
  rw [abs_mul, hφ w t]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le

/-- Helper: if two sums of a linear function and a `tanh` network agree, the linear functions agree
(their difference is bounded). If the units read the input through vectors that are linearly
independent over `ℚ` and the output reads every unit, the networks are isomorphic up to signs. -/
private theorem iso_of_eq_gtr {I U U' : Type} {n : ℕ} [Fintype I] [Fintype U]
    [Fintype U'] (N : TanhNet I n U) (N' : TanhNet I n U')
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (A A' : I → Fin n → ℝ)
    (hN : LinearIndependent ℚ N.ωIn) (hN' : LinearIndependent ℚ N'.ωIn)
    (hout : ∀ u, N.out u ≠ 0) (hout' : ∀ u, N'.out u ≠ 0)
    (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    (h : ∀ t r, ∑ i, A i r * t i + N.output φ t r = ∑ i, A' i r * t i + N'.output φ' t r) :
    (∀ i r, A i r = A' i r) ∧ N.IsoUpToSigns N' := by
  classical
  have hA : ∀ i r, A i r = A' i r := by
    intro i r
    refine sub_eq_zero.1 (eq_zero_of_bounded_gtr
      (K := (|N'.c r| + ∑ w, |N'.out w r|) + (|N.c r| + ∑ w, |N.out w r|)) fun τ => ?_)
    -- the inputs on the axis `i`
    have h1 := h (Pi.single i τ) r
    have h2 : ∀ B : I → Fin n → ℝ, ∑ j, B j r * Pi.single (M := fun _ : I => ℝ) i τ j
        = B i r * τ := by
      intro B
      rw [Finset.sum_eq_single i, Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [h2, h2] at h1
    have h3 : τ * (A i r - A' i r)
        = N'.output φ' (Pi.single i τ) r - N.output φ (Pi.single i τ) r := by linarith
    rw [h3]
    exact (abs_sub _ _).trans
      (add_le_add (abs_output_le_gtr N' hφ' _ r) (abs_output_le_gtr N hφ _ r))
  refine ⟨hA, N.isoUpToSigns_of_linearIndependent N' hφ hφ' hN hN' hout hout' fun t r => ?_⟩
  have h1 := h t r
  simp only [hA] at h1
  exact add_left_cancel h1

/-! ### Linear algebra -/

/-- Helper: two factorizations `A B = A' B'` through `ℝ^d` differ by one invertible matrix, when
`A` has a left inverse and `B` a right inverse. -/
private theorem factor_gtr {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype m] [Fintype n]
    {A A' : Matrix m d ℝ} {B B' : Matrix d n ℝ} {Al : Matrix d m ℝ} {Br : Matrix n d ℝ}
    (hA : Al * A = 1) (hB : B * Br = 1) (h : A * B = A' * B') :
    ∃ G : GL d ℝ, A' = A * (G : Matrix d d ℝ) ∧ B' = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * B := by
  -- `G = A⁺ A'` has the inverse `H = B' B⁺`
  have h1 : (Al * A') * (B' * Br) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', ← h, Matrix.mul_assoc, hB, Matrix.mul_one, hA]
  have h2 : (B' * Br) * (Al * A') = 1 := mul_eq_one_comm.1 h1
  refine ⟨⟨Al * A', B' * Br, h1, h2⟩, ?_, ?_⟩
  · show A' = A * (Al * A')
    calc A' = A' * ((B' * Br) * (Al * A')) := by rw [h2, Matrix.mul_one]
      _ = (A' * B') * Br * (Al * A') := by simp only [Matrix.mul_assoc]
      _ = A * (Al * A') := by rw [← h, Matrix.mul_assoc A, hB, Matrix.mul_one]
  · show B' = (B' * Br) * B
    calc B' = ((B' * Br) * (Al * A')) * B' := by rw [h2, Matrix.one_mul]
      _ = (B' * Br) * (Al * (A' * B')) := by simp only [Matrix.mul_assoc]
      _ = (B' * Br) * B := by rw [← h, ← Matrix.mul_assoc Al, hA, Matrix.one_mul]

/-- Helper: the right factor of a product, when the left factor changes by `G`. -/
private theorem cancel_left_gtr {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype m]
    {A A' : Matrix m d ℝ} {B B' : Matrix d n ℝ} {Al : Matrix d m ℝ} (hA : Al * A = 1)
    {G : GL d ℝ} (hG : A' = A * (G : Matrix d d ℝ)) (h : A' * B' = A * B) :
    B' = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * B := by
  have h1 : (G : Matrix d d ℝ) * B' = B := by
    calc (G : Matrix d d ℝ) * B' = Al * (A * (G : Matrix d d ℝ) * B') := by
          rw [Matrix.mul_assoc A, ← Matrix.mul_assoc Al, hA, Matrix.one_mul]
      _ = B := by rw [← hG, h, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  rw [← h1, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Helper: the left factor of a product, when the right factor changes by `G⁻¹`. -/
private theorem cancel_right_gtr {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype n]
    {A A' : Matrix m d ℝ} {B B' : Matrix d n ℝ} {Br : Matrix n d ℝ} (hB : B * Br = 1)
    {G : GL d ℝ} (hG : B' = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * B) (h : A' * B' = A * B) :
    A' = A * (G : Matrix d d ℝ) := by
  have h1 : A' * ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) = A := by
    calc A' * ((G⁻¹ : GL d ℝ) : Matrix d d ℝ)
        = A' * (((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * B) * Br := by
          rw [Matrix.mul_assoc A', Matrix.mul_assoc _ B, hB, Matrix.mul_one]
      _ = A := by rw [← hG, h, Matrix.mul_assoc, hB, Matrix.mul_one]
  rw [← h1, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- Helper: a matrix with `d` columns has a left inverse if `d` of its rows form an invertible
matrix. -/
private theorem exists_left_inverse_gtr {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]
    (A : Matrix m d ℝ) (ρ : d ↪ m) (h : IsUnit (A.submatrix ρ id).det) :
    ∃ Al : Matrix d m ℝ, Al * A = 1 := by
  classical
  refine ⟨(A.submatrix ρ id)⁻¹ * (1 : Matrix m m ℝ).submatrix ρ id, ?_⟩
  rw [Matrix.mul_assoc]
  have h1 : (1 : Matrix m m ℝ).submatrix ρ id * A = A.submatrix ρ id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, Matrix.nonsing_inv_mul _ h]

/-- Helper: a matrix with `d` rows has a right inverse if `d` of its columns form an invertible
matrix. -/
private theorem exists_right_inverse_gtr {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]
    (B : Matrix d n ℝ) (c : d ↪ n) (h : IsUnit (B.submatrix id c).det) :
    ∃ Br : Matrix n d ℝ, B * Br = 1 := by
  classical
  refine ⟨(1 : Matrix n n ℝ).submatrix id c * (B.submatrix id c)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  have h1 : B * (1 : Matrix n n ℝ).submatrix id c = B.submatrix id c := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, Matrix.mul_nonsing_inv _ h]

/-! ### Bijections of the hidden units that keep the layers -/

/-- Helper: a bijection of the hidden units that keeps the layer of every unit is a family of
bijections of the layers. -/
private theorem exists_perm_layers_gtr {ι : Type} {hid : ι → Type} [∀ ℓ, Finite (hid ℓ)]
    (π : (Σ ℓ, hid ℓ) ≃ Σ ℓ, hid ℓ) (h : ∀ u, (π u).1 = u.1) :
    ∃ p : ∀ ℓ, hid ℓ ≃ hid ℓ, ∀ ℓ i, π ⟨ℓ, i⟩ = ⟨ℓ, p ℓ i⟩ := by
  have h1 : ∀ ℓ i, ∃ j, π ⟨ℓ, i⟩ = ⟨ℓ, j⟩ := by
    intro ℓ i
    have h2 := h ⟨ℓ, i⟩
    generalize π ⟨ℓ, i⟩ = v at h2
    obtain ⟨k, j⟩ := v
    dsimp only at h2
    subst h2
    exact ⟨j, rfl⟩
  choose f hf using h1
  have hinj : ∀ ℓ, Function.Injective (f ℓ) := by
    intro ℓ i j hij
    have h2 : π ⟨ℓ, i⟩ = π ⟨ℓ, j⟩ := by rw [hf, hf, hij]
    exact sigma_mk_injective (π.injective h2)
  exact ⟨fun ℓ => Equiv.ofBijective (f ℓ) (Finite.injective_iff_bijective.1 (hinj ℓ)), hf⟩

/-- Helper: a bijection of the units that keeps the relation "in an earlier layer" keeps the
layers, also when some layers are empty: compare the numbers of units in earlier layers. -/
private theorem layer_eq_of_lt_iff_gtr {L : ℕ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]
    (π : (Σ ℓ, hid ℓ) ≃ Σ ℓ, hid ℓ) (h : ∀ u v, (π v).1 < (π u).1 ↔ v.1 < u.1)
    (u : Σ ℓ, hid ℓ) : (π u).1 = u.1 := by
  classical
  -- the units before layer `k`
  let S : Fin L → Finset (Σ ℓ, hid ℓ) := fun k => Finset.univ.filter fun v => v.1 < k
  have hS : ∀ k v, v ∈ S k ↔ v.1 < k := fun k v => by simp [S]
  have h1 : (S u.1).map π.toEmbedding = S (π u).1 := by
    ext v
    rw [Finset.mem_map_equiv, hS, hS, ← h, Equiv.apply_symm_apply]
  have h2 : (S u.1).card = (S (π u).1).card := by rw [← h1, Finset.card_map]
  have hlt : ∀ w w' : Σ ℓ, hid ℓ, w.1 < w'.1 → (S w.1).card < (S w'.1).card := by
    intro w w' hw
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun v hv => ?_) |>.2 ⟨w, ?_, ?_⟩)
    · exact (hS _ _).2 (((hS _ _).1 hv).trans hw)
    · exact (hS _ _).2 hw
    · exact fun hv => lt_irrefl _ ((hS _ _).1 hv)
  rcases lt_trichotomy (π u).1 u.1 with h3 | h3 | h3
  · exact absurd h2 (hlt _ _ h3).ne'
  · exact h3
  · exact absurd h2 (hlt _ _ h3).ne

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Nonempty T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-! ### The generic conditions -/

omit [Fintype T] [Nonempty T] [DecidableEq d] in
/-- Helper: an entry of a product of two matrices that depend linearly on the weights is analytic in
the weights. -/
private theorem analytic_entry_gtr {A : Arch T d L} {m n : Type}
    (X : Params A dIn dOut →ₗ[ℝ] Matrix m d ℝ) (Y : Params A dIn dOut →ₗ[ℝ] Matrix d n ℝ)
    (j : m) (i : n) : AnalyticOnNhd ℝ (fun θ => (X θ * Y θ) j i) Set.univ := by
  have hentry : ∀ {p q : Type} (Φ : Params A dIn dOut →ₗ[ℝ] Matrix p q ℝ) (a : p) (b : q),
      AnalyticOnNhd ℝ (fun θ => Φ θ a b) Set.univ := by
    intro p q Φ a b
    let l : Params A dIn dOut →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ a b ∘ₗ Φ
    rw [show (fun θ => Φ θ a b) = ⇑l from rfl, ← LinearMap.coe_toContinuousLinearMap' l]
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun a _ => (hentry X j a).mul (hentry Y a i)

omit [Fintype T] [Nonempty T] [DecidableEq d] in
/-- Helper: at almost all weights no entry of the product of two matrices of the weights is zero, if
there are weights where all entries of both matrices are `1`. -/
private theorem ae_entry_ne_gtr {A : Arch T d L} (hd : 1 ≤ Fintype.card d)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] {m n : Type} [Finite m] [Finite n]
    (X : Params A dIn dOut →ₗ[ℝ] Matrix m d ℝ) (Y : Params A dIn dOut →ₗ[ℝ] Matrix d n ℝ)
    (h : ∃ θ, (∀ j a, X θ j a = 1) ∧ ∀ a i, Y θ a i = 1) :
    ∀ᵐ θ ∂μ, ∀ j i, (X θ * Y θ) j i ≠ 0 := by
  have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hd)
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
  obtain ⟨θ₀, h1, h2⟩ := h
  have hnull := measure_zeroSet_of_analytic μ (analytic_entry_gtr X Y j i)
    ⟨θ₀, by simpa [Matrix.mul_apply, h1, h2] using hc⟩
  rw [ae_iff]
  simpa only [ne_eq, not_not] using hnull

/-- The vectors `E W_read` of all hidden units, over all layers. -/
private def inVec_gtr (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ) (u : Σ ℓ, hid ℓ)
    (j : dIn) : ℝ :=
  (E * R u.1) j u.2

/-- The generic conditions on the weights: the vectors `E W_read` of all hidden units are linearly
independent over `ℚ`, the products `W_write^k W_read^ℓ` and `W_write^ℓ D` have no zero entry, and
the square submatrices of `D` and `E` are invertible. -/
private def Good_gtr (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) : Prop :=
  LinearIndependent ℚ (inVec_gtr E R) ∧ (∀ k ℓ j i, (W k * R ℓ) j i ≠ 0) ∧
    (∀ ℓ j r, (W ℓ * D) j r ≠ 0) ∧ (∀ c : d ↪ dOut, IsUnit (D.submatrix id c).det) ∧
      ∀ ρ : d ↪ dIn, IsUnit (E.submatrix ρ id).det

omit [Fintype T] [Nonempty T] [DecidableEq d] in
/-- Helper: at almost all weights the vectors `E W_read` of all hidden units are linearly
independent over `ℚ`: every rational relation is a nonzero analytic condition, and there are
countably many. -/
private theorem ae_linearIndependent_gtr [Nonempty dIn] (hd : 1 ≤ Fintype.card d)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, LinearIndependent ℚ (inVec_gtr (hid := hid) θ.E θ.read) := by
  classical
  have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hd)
  obtain ⟨j⟩ := ‹Nonempty dIn›
  let lE : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ] Matrix dIn d ℝ :=
    { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lR : ∀ ℓ, Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ]
      Matrix d (hid ℓ) ℝ := fun ℓ =>
    { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : ∀ᵐ θ ∂μ, ∀ q : (Σ ℓ, hid ℓ) → ℚ, q ≠ 0 →
      ∑ u, (q u : ℝ) * (lE θ * lR u.1 θ) j u.2 ≠ 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q = 0
    · exact Filter.Eventually.of_forall fun θ h => absurd hq h
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hq
    -- the weights where only the unit `v` reads the hidden state
    let θ₀ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut :=
      ⟨fun _ _ => 1, fun k _ i => if (⟨k, i⟩ : Σ ℓ, hid ℓ) = v then 1 else 0, 0, 0⟩
    have h2 : ∀ u : (Σ ℓ, hid ℓ), (lE θ₀ * lR u.1 θ₀) j u.2
        = if u = v then (Fintype.card d : ℝ) else 0 := by
      intro u
      have h3 : ∀ a, lE θ₀ j a * lR u.1 θ₀ a u.2 = if u = v then 1 else 0 := fun a => one_mul _
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun a _ => h3 a]
      split_ifs <;> simp
    have hnull := measure_zeroSet_of_analytic μ
      (f := fun θ => ∑ u : (Σ ℓ, hid ℓ), (q u : ℝ) * (lE θ * lR u.1 θ) j u.2)
      (Finset.analyticOnNhd_fun_sum _ fun u _ =>
        analyticOnNhd_const.mul (analytic_entry_gtr lE (lR u.1) j u.2))
      ⟨θ₀, by
        simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact mul_ne_zero (Rat.cast_ne_zero.2 hv) hc⟩
    have h4 : ∀ᵐ θ ∂μ, ∑ u, (q u : ℝ) * (lE θ * lR u.1 θ) j u.2 ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hnull
    filter_upwards [h4] with θ h4 _ using h4
  filter_upwards [h1] with θ h1
  refine Fintype.linearIndependent_iff.2 fun q hq => ?_
  by_contra h2
  refine h1 q (fun h3 => h2 fun u => congrFun h3 u) ?_
  have h3 := congrFun hq j
  simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply] at h3
  exact h3

omit [Nonempty T] in
/-- Helper: almost all weights satisfy the generic conditions. -/
private theorem ae_good_gtr [Nonempty dIn] (hd : 1 ≤ Fintype.card d)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Good_gtr (hid := hid) θ.E θ.read θ.write θ.D := by
  let lD : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ] Matrix d dOut ℝ :=
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lR : ∀ ℓ, Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ]
      Matrix d (hid ℓ) ℝ := fun ℓ =>
    { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lW : ∀ ℓ, Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ]
      Matrix (hid ℓ) d ℝ := fun ℓ =>
    { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : ∀ᵐ θ ∂μ, ∀ k ℓ j i, (lW k θ * lR ℓ θ) j i ≠ 0 :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun ℓ => ae_entry_ne_gtr hd μ (lW k) (lR ℓ)
      ⟨⟨0, fun _ _ _ => 1, fun _ _ _ => 1, 0⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ j r, (lW ℓ θ * lD θ) j r ≠ 0 :=
    ae_all_iff.2 fun ℓ => ae_entry_ne_gtr hd μ (lW ℓ) lD
      ⟨⟨0, 0, fun _ _ _ => 1, fun _ _ => 1⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  filter_upwards [ae_linearIndependent_gtr hd μ, h1, h2, ae_isUnit_det_submatrix μ]
    with θ h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3.2.1, h3.2.2.1⟩

/-! ### The `tanh` network of the hidden units -/

/-- The network on the hidden units `(ℓ, i)`: a unit reads the input and all units of earlier
layers, and the output reads all units. -/
private def net_gtr {n : ℕ} (e : Fin n ≃ dOut) (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ)
    (hp : LinearIndependent ℚ (inVec_gtr E R)) : TanhNet dIn n (Σ ℓ, hid ℓ) where
  ωIn := inVec_gtr E R
  ω u v := if v.1 < u.1 then (W v.1 * R u.1) v.2 u.2 else 0
  θ _ := 0
  c _ := 0
  out u r := (W u.1 * D) u.2 (e r)
  lvl u := u.1
  lt_of_edge u v h := by
    by_contra h1
    exact h (ite_eq_right h1)
  parent u := Or.inl (Function.ne_iff.1 (hp.ne_zero u))

/-- The function of the hidden unit `u = (ℓ, i)` at the input whose rows are all `x`. -/
private noncomputable def phi_gtr
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    (u : Σ ℓ, hid ℓ) (x : dIn → ℝ) : ℝ :=
  Real.tanh ((hidden (Arch.mlp Real.tanh id hid) 1 θ (Matrix.of fun _ => x) u.1.castSucc
    * θ.read u.1) t₀ u.2)

omit [Fintype T] [Nonempty T] [Fintype dOut] in
/-- Helper: the row `t₀` of the hidden state `k` is `x E` plus the outputs of the layers before the
state `k`. -/
private theorem row_gtr
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T) (x : dIn → ℝ)
    (k : Fin (L + 1)) (b : d) :
    hidden (Arch.mlp Real.tanh id hid) 1 θ (Matrix.of fun _ => x) k t₀ b
      = (∑ i, x i * θ.E i b) + ∑ ℓ : Fin L, (if ℓ.castSucc < k then (1 : ℝ) else 0)
          * ∑ j, phi_gtr θ t₀ ⟨ℓ, j⟩ x * θ.write ℓ j b := by
  induction k using Fin.induction with
  | zero =>
    rw [hidden_zero, Matrix.mul_apply]
    simp
  | succ ℓ ih =>
    rw [hidden_succ, Pi.one_apply, Matrix.mul_one, Matrix.add_apply, ih, add_assoc]
    congr 1
    -- the layers before `ℓ + 1` are the layers before `ℓ`, and `ℓ`
    have h1 : ∀ k : Fin L, (if k.castSucc < ℓ.succ then (1 : ℝ) else 0)
        = (if k.castSucc < ℓ.castSucc then 1 else 0) + if k = ℓ then 1 else 0 := by
      intro k
      rcases lt_trichotomy k ℓ with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    simp only [h1, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ℓ, ite_eq_left rfl, one_mul, Matrix.mul_apply]
    · rfl
    · intro k _ hk
      rw [ite_eq_right hk, zero_mul]
    · exact fun h => absurd (Finset.mem_univ ℓ) h

omit [Fintype T] [Nonempty T] [Fintype dOut] in
/-- Helper: the hidden state `k` times a matrix, in the form of the sum over the parents. -/
private theorem hidden_mul_gtr
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    {n : Type} (N : Matrix d n ℝ) (x : dIn → ℝ) (k : Fin (L + 1)) (i : n) :
    (hidden (Arch.mlp Real.tanh id hid) 1 θ (Matrix.of fun _ => x) k * N) t₀ i
      = ∑ j, (θ.E * N) j i * x j + ∑ v : (Σ ℓ, hid ℓ),
          (if v.1.castSucc < k then (θ.write v.1 * N) v.2 i else 0) * phi_gtr θ t₀ v x := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [row_gtr θ t₀ x k, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : ℓ.castSucc < k
    · simp only [h, ite_true, one_mul, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    · simp only [h, ite_false, zero_mul, Finset.sum_const_zero]

omit [Fintype T] [Nonempty T] [Fintype dOut] in
/-- Helper: the functions of the hidden units are the functions of the nodes of the network. -/
private theorem isNodeMap_gtr
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    {n : ℕ} (e : Fin n ≃ dOut) (hp) :
    (net_gtr (hid := hid) e θ.E θ.read θ.write θ.D hp).IsNodeMap (phi_gtr θ t₀) := by
  intro u x
  rw [phi_gtr, hidden_mul_gtr θ t₀ (θ.read u.1) x u.1.castSucc u.2]
  simp only [Fin.castSucc_lt_castSucc_iff]
  congr 1
  exact (add_zero _).symm

omit [Fintype T] [Nonempty T] [Fintype dOut] in
/-- Helper: the row `t₀` of the output is a linear function of `x` plus the network. -/
private theorem eval_gtr
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    {n : ℕ} (e : Fin n ≃ dOut) (hp) (x : dIn → ℝ) (r : Fin n) :
    eval (Arch.mlp Real.tanh id hid) 1 θ (Matrix.of fun _ => x) t₀ (e r)
      = ∑ i, (θ.E * θ.D) i (e r) * x i
        + (net_gtr (hid := hid) e θ.E θ.read θ.write θ.D hp).output (phi_gtr θ t₀) x r := by
  have h1 := hidden_mul_gtr θ t₀ θ.D x (Fin.last L) (e r)
  simp only [Fin.castSucc_lt_last, ite_true] at h1
  refine h1.trans (congrArg₂ (· + ·) rfl ?_)
  exact (zero_add _).symm

/-! ### Permutations and signs of rows and columns -/

/-- The rows of `X`, permuted by `p` and with the signs `σ`. -/
private def rowS_gtr {m n : Type} (σ : m → ℝ) (p : m ≃ m) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i a => σ i * X (p i) a

/-- The columns of `X`, permuted by `p` and with the signs `σ`. -/
private def colS_gtr {m n : Type} (σ : n → ℝ) (p : n ≃ n) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun a i => σ i * X a (p i)

/-- Helper: signed permuted columns of a product. -/
private theorem mul_colS_gtr {l m n : Type} [Fintype m] (σ : n → ℝ) (p : n ≃ n)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (X * colS_gtr σ p Y) j i = σ i * (X * Y) j (p i) := by
  simp only [Matrix.mul_apply, colS_gtr, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: signed permuted rows of a product. -/
private theorem rowS_mul_gtr {l m n : Type} [Fintype m] (σ : l → ℝ) (p : l ≃ l)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (rowS_gtr σ p X * Y) j i = σ j * (X * Y) (p j) i := by
  simp only [Matrix.mul_apply, rowS_gtr, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: a sign squares to one. -/
private theorem sign_mul_self_gtr {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Helper: a matrix from its signed permuted columns. -/
private theorem of_colS_gtr {m n : Type} {σ : n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : n ≃ n)
    {X Y : Matrix m n ℝ} (h : colS_gtr σ p X = Y) (a : m) (i : n) :
    X a (p i) = σ i * Y a i := by
  rw [← h]
  show X a (p i) = σ i * (σ i * X a (p i))
  rw [← mul_assoc, sign_mul_self_gtr (hσ i), one_mul]

/-- Helper: the same for signed permuted rows. -/
private theorem of_rowS_gtr {m n : Type} {σ : m → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : m ≃ m)
    {X Y : Matrix m n ℝ} (h : rowS_gtr σ p X = Y) (i : m) (a : n) :
    X (p i) a = σ i * Y i a := by
  rw [← h]
  show X (p i) a = σ i * (σ i * X (p i) a)
  rw [← mul_assoc, sign_mul_self_gtr (hσ i), one_mul]

/-! ### The theorem -/

/-- **Residual networks of `tanh` layers without normalization:** there is a set of weights of full
measure in which two weights with the same function differ by one change of basis `G` at all hidden
states and by permutations `π ℓ` and sign flips `s ℓ` of the hidden units. -/
theorem ae_global_tanh_residual (hd : 1 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ 𝒢 : Set (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut), (∀ᵐ θ ∂μ, θ ∈ 𝒢) ∧
      ∀ θ ∈ 𝒢, ∀ θ' ∈ 𝒢,
        eval (Arch.mlp Real.tanh id hid) 1 θ = eval (Arch.mlp Real.tanh id hid) 1 θ' →
        ∃ (G : GL d ℝ) (π : ∀ ℓ, hid ℓ ≃ hid ℓ) (s : ∀ ℓ, hid ℓ → ℝ),
          (∀ ℓ i, s ℓ i = 1 ∨ s ℓ i = -1) ∧
          θ'.E = θ.E * (G : Matrix d d ℝ) ∧
          (∀ ℓ a i, θ'.read ℓ a (π ℓ i)
            = s ℓ i * (((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.read ℓ) a i) ∧
          (∀ ℓ i a, θ'.write ℓ (π ℓ i) a = s ℓ i * (θ.write ℓ * (G : Matrix d d ℝ)) i a) ∧
          θ'.D = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.D := by
  classical
  have : Nonempty dIn := Fintype.card_pos_iff.1 (hd.trans hdIn)
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hdOut
  let e := (Fintype.equivFin dOut).symm
  refine ⟨{θ | Good_gtr (hid := hid) θ.E θ.read θ.write θ.D}, ae_good_gtr hd μ, ?_⟩
  intro θ hθ θ' hθ' heq
  -- the output reads every hidden unit
  have hout : ∀ (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut)
      (hθ : Good_gtr (hid := hid) θ.E θ.read θ.write θ.D) (u : Σ ℓ, hid ℓ),
      (net_gtr (hid := hid) e θ.E θ.read θ.write θ.D hθ.1).out u ≠ 0 := fun θ hθ u h =>
    hθ.2.2.1 u.1 u.2 _ (congrFun h ⟨0, Fintype.card_pos_iff.2 ⟨c (Fintype.card_pos_iff.1 hd).some⟩⟩)
  -- the linear parts agree, and the other products up to a bijection `π` and signs `s`
  obtain ⟨hED, π, s, hs, h1, h2, -, -, h3⟩ := iso_of_eq_gtr
    (net_gtr (hid := hid) e θ.E θ.read θ.write θ.D hθ.1)
    (net_gtr (hid := hid) e θ'.E θ'.read θ'.write θ'.D hθ'.1)
    (fun i r => (θ.E * θ.D) i (e r)) (fun i r => (θ'.E * θ'.D) i (e r)) hθ.1 hθ'.1
    (hout θ hθ) (hout θ' hθ') (isNodeMap_gtr θ t₀ e hθ.1) (isNodeMap_gtr θ' t₀ e hθ'.1)
    fun x r => by rw [← eval_gtr, ← eval_gtr, heq]
  dsimp only [net_gtr, inVec_gtr] at h1 h2 h3
  have hs0 : ∀ u, s u ≠ 0 := by
    intro u h
    have h4 := sign_mul_self_gtr (hs u)
    rw [h, zero_mul] at h4
    exact zero_ne_one h4
  -- the bijection keeps the layers
  have hπ : ∀ u, (π u).1 = u.1 := by
    refine layer_eq_of_lt_iff_gtr π fun u v => ?_
    have h4 := h2 u v
    by_cases huv : v.1 < u.1 <;> by_cases huv' : (π v).1 < (π u).1 <;>
      simp only [huv, huv', ite_true, ite_false, zero_mul, mul_zero, iff_true, iff_false,
        not_true] at h4 ⊢
    · exact mul_ne_zero (mul_ne_zero (hs0 u) (hθ.2.1 _ _ _ _)) (hs0 v) h4.symm
    · exact hθ'.2.1 _ _ _ _ h4
  obtain ⟨p, hpπ⟩ := exists_perm_layers_gtr π hπ
  -- the embedding and the readout agree up to one change of basis
  obtain ⟨El, hEl⟩ := exists_left_inverse_gtr θ.E ρ (hθ.2.2.2.2 ρ)
  obtain ⟨Dr, hDr⟩ := exists_right_inverse_gtr θ.D c (hθ.2.2.2.1 c)
  have hED' : θ.E * θ.D = θ'.E * θ'.D := by
    ext i r
    have h4 := hED i (e.symm r)
    rwa [e.apply_symm_apply] at h4
  obtain ⟨G, hE, hD⟩ := factor_gtr hEl hDr hED'
  refine ⟨G, p, fun ℓ i => s ⟨ℓ, i⟩, fun ℓ i => hs _, hE, fun ℓ => ?_, fun ℓ => ?_, hD⟩
  · -- the reads
    refine of_colS_gtr (fun i => hs ⟨ℓ, i⟩) (p ℓ) (cancel_left_gtr hEl hE ?_)
    ext j i
    have h4 := h1 ⟨ℓ, i⟩ j
    rw [hpπ] at h4
    dsimp only at h4
    rw [mul_colS_gtr, h4, ← mul_assoc, sign_mul_self_gtr (hs _), one_mul]
  · -- the writes
    refine of_rowS_gtr (fun i => hs ⟨ℓ, i⟩) (p ℓ) (cancel_right_gtr hDr hD ?_)
    ext i r
    have h4 := h3 ⟨ℓ, i⟩ (e.symm r)
    rw [hpπ, e.apply_symm_apply] at h4
    dsimp only at h4
    rw [rowS_mul_gtr, h4, ← mul_assoc, sign_mul_self_gtr (hs _), one_mul]

end Skips
