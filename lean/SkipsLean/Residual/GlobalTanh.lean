import SkipsLean.Literature.TanhNetworks
import SkipsLean.Network.Blocks
import SkipsLean.Dimension.Space
import SkipsLean.Generic.Params

/-!
# Networks of `tanh` layers are globally identifiable

Paper (extended abstract): Appendix B, "Global form for `tanh` layers": "The residual network
computes `x ↦ x E D + g(x)`, where `g` is a `tanh` network on a directed acyclic graph: the hidden
units of layer `ℓ` read the input through `E W_read^ℓ` and the hidden units of every earlier layer
`k` through `W_write^k W_read^ℓ`, and the output reads the hidden units of layer `k` through
`W_write^k D`. As `g` is bounded, two parameters with the same function have the same `E D` and the
same `g`. At generic weights these products have no zero entry and no two hidden units of a layer
have the same incoming weights up to sign, and [Vlačić and Bölcskei] prove that two such `tanh`
networks with the same function differ by permutations and sign flips of their hidden units. So the
products agree up to these, and as `E` and `D` have rank `d_model`, the factors agree up to one
invertible `G` at all hidden states. Hence two generic parameters with the same function differ by
one change of basis `G` and by permutations and sign flips of hidden units. Without skips, the same
argument with the products `E W_read^1`, `W_write^{ℓ-1} W_read^ℓ` and `W_write^L D` gives one
change of basis at each hidden state […]."

Both theorems take the cited result as the hypothesis `VlacicBolcskeiTanh`
(`Literature/TanhNetworks.lean`). "Two generic parameters" are two elements of a set of full
measure. `T` is the set of tokens; the layers act on each token alone.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Two networks with the same function -/

/-- Helper: a linear function of one variable that is bounded is zero. -/
private theorem eq_zero_of_bounded_gtn {v K : ℝ} (h : ∀ t : ℝ, |t * v| ≤ K) : v = 0 := by
  by_contra hv
  have h1 := h ((K + 1) / v)
  rw [div_mul_cancel₀ _ hv] at h1
  linarith [le_abs_self (K + 1)]

/-- Helper: the function of a `tanh` network is bounded. -/
private theorem abs_output_le_gtn {I U : Type} {n : ℕ} [Fintype I] [Fintype U] (N : TanhNet I n U)
    {φ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (t : I → ℝ) (r : Fin n) :
    |N.output φ t r| ≤ |N.c r| + ∑ w, |N.out w r| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun w _ => ?_)))
  rw [abs_mul, hφ w t]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le

/-- Helper: if two sums of a linear function and a regular `tanh` network agree, the linear
functions agree (their difference is bounded), and the two networks are isomorphic up to signs. -/
private theorem iso_of_eq_gtn (hVB : VlacicBolcskeiTanh) {I U U' : Type} {n : ℕ} [Fintype I]
    [Nonempty I] [Fintype U] [Fintype U'] (N : TanhNet I n U) (N' : TanhNet I n U')
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (A A' : I → Fin n → ℝ) (hN : N.Regular)
    (hN' : N'.Regular) (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    (h : ∀ t r, ∑ i, A i r * t i + N.output φ t r = ∑ i, A' i r * t i + N'.output φ' t r) :
    (∀ i r, A i r = A' i r) ∧ N.IsoUpToSigns N' := by
  classical
  have hA : ∀ i r, A i r = A' i r := by
    intro i r
    refine sub_eq_zero.1 (eq_zero_of_bounded_gtn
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
      (add_le_add (abs_output_le_gtn N' hφ' _ r) (abs_output_le_gtn N hφ _ r))
  refine ⟨hA, hVB I n U U' N N' φ φ' hN hN' hφ hφ' fun t r => ?_⟩
  have h1 := h t r
  simp only [hA] at h1
  exact add_left_cancel h1

/-! ### Linear algebra -/

/-- Helper: two factorizations `A B = A' B'` through `ℝ^d` differ by one invertible matrix, when
`A` has a left inverse and `B` a right inverse. -/
private theorem factor_gtn {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype m] [Fintype n]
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
private theorem cancel_left_gtn {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype m]
    {A A' : Matrix m d ℝ} {B B' : Matrix d n ℝ} {Al : Matrix d m ℝ} (hA : Al * A = 1)
    {G : GL d ℝ} (hG : A' = A * (G : Matrix d d ℝ)) (h : A' * B' = A * B) :
    B' = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * B := by
  have h1 : (G : Matrix d d ℝ) * B' = B := by
    calc (G : Matrix d d ℝ) * B' = Al * (A * (G : Matrix d d ℝ) * B') := by
          rw [Matrix.mul_assoc A, ← Matrix.mul_assoc Al, hA, Matrix.one_mul]
      _ = B := by rw [← hG, h, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  rw [← h1, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Helper: the left factor of a product, when the right factor changes by `G⁻¹`. -/
private theorem cancel_right_gtn {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype n]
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
private theorem exists_left_inverse_gtn {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]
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
private theorem exists_right_inverse_gtn {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]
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
private theorem exists_perm_layers_gtn {ι : Type} {hid : ι → Type} [∀ ℓ, Finite (hid ℓ)]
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
private theorem layer_eq_of_lt_iff_gtn {L : ℕ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]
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
/-- Helper: for two matrices `X θ`, `Y θ` that depend linearly on the weights, the number
`(X Y)_{j i} + s (X Y)_{j i'}` is nonzero at almost all weights if it is nonzero at some weights. -/
private theorem ae_entry_ne_gtn {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {m n : Type} (X : Params A dIn dOut →ₗ[ℝ] Matrix m d ℝ)
    (Y : Params A dIn dOut →ₗ[ℝ] Matrix d n ℝ) (j : m) (i i' : n) (s : ℝ)
    (h : ∃ θ, (X θ * Y θ) j i + s * (X θ * Y θ) j i' ≠ 0) :
    ∀ᵐ θ ∂μ, (X θ * Y θ) j i + s * (X θ * Y θ) j i' ≠ 0 := by
  have hentry : ∀ {p q : Type} (Φ : Params A dIn dOut →ₗ[ℝ] Matrix p q ℝ) (a : p) (b : q),
      AnalyticOnNhd ℝ (fun θ => Φ θ a b) Set.univ := by
    intro p q Φ a b
    let l : Params A dIn dOut →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ a b ∘ₗ Φ
    rw [show (fun θ => Φ θ a b) = ⇑l from rfl, ← LinearMap.coe_toContinuousLinearMap' l]
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  have hprod : ∀ b : n, AnalyticOnNhd ℝ (fun θ => (X θ * Y θ) j b) Set.univ := by
    intro b
    simp only [Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun a _ => (hentry X j a).mul (hentry Y a b)
  have hnull := measure_zeroSet_of_analytic μ
    ((hprod i).fun_add (analyticOnNhd_const.mul (hprod i')) : AnalyticOnNhd ℝ
      (fun θ => (X θ * Y θ) j i + s * (X θ * Y θ) j i') Set.univ) h
  rw [ae_iff]
  simpa only [ne_eq, not_not] using hnull

/-- The generic condition on a matrix `P` of products of weights: no entry is zero, and in every row
the entries of two different columns differ, also up to a sign. -/
private def ProdGood_gtn {m n : Type} (P : Matrix m n ℝ) : Prop :=
  ∀ j i, P j i ≠ 0 ∧ ∀ i', i ≠ i' → P j i + 1 * P j i' ≠ 0 ∧ P j i + (-1) * P j i' ≠ 0

omit [Fintype T] [Nonempty T] [DecidableEq d] in
/-- Helper: almost all weights satisfy `ProdGood_gtn` for the product of two matrices of the
weights, if for every column there are weights where `X` has the entries `1` and `Y` has the
entries `1` in this column and `0` in the others. -/
private theorem ae_prodGood_gtn {A : Arch T d L} (hd : 1 ≤ Fintype.card d)
    (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {m n : Type} [Finite m] [Finite n]
    (X : Params A dIn dOut →ₗ[ℝ] Matrix m d ℝ) (Y : Params A dIn dOut →ₗ[ℝ] Matrix d n ℝ)
    (h : ∀ i : n, ∃ θ, (∀ j a, X θ j a = 1) ∧ (∀ a, Y θ a i = 1) ∧
      ∀ i', i ≠ i' → ∀ a, Y θ a i' = 0) :
    ∀ᵐ θ ∂μ, ProdGood_gtn (X θ * Y θ) := by
  have hc : (Fintype.card d : ℝ) ≠ 0 := by
    have : 0 < Fintype.card d := hd
    positivity
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
  obtain ⟨θ₀, h1, h2, h3⟩ := h i
  -- at the witness the entry in column `i` is `d`, the entry in another column is `0`
  have h4 : (X θ₀ * Y θ₀) j i = Fintype.card d := by
    simp [Matrix.mul_apply, h1, h2]
  have h5 : ∀ i', i ≠ i' → (X θ₀ * Y θ₀) j i' = 0 := by
    intro i' hi
    simp [Matrix.mul_apply, h3 i' hi]
  have h6 := ae_entry_ne_gtn μ X Y j i i 0 ⟨θ₀, by rw [h4, zero_mul, add_zero]; exact hc⟩
  have h7 : ∀ᵐ θ ∂μ, ∀ i', i ≠ i' → (X θ * Y θ) j i + 1 * (X θ * Y θ) j i' ≠ 0 ∧
      (X θ * Y θ) j i + (-1) * (X θ * Y θ) j i' ≠ 0 := by
    refine ae_all_iff.2 fun i' => ?_
    by_cases hi : i = i'
    · exact Filter.Eventually.of_forall fun θ h => absurd hi h
    · have h8 := ae_entry_ne_gtn μ X Y j i i' 1
        ⟨θ₀, by rw [h4, h5 i' hi, mul_zero, add_zero]; exact hc⟩
      have h9 := ae_entry_ne_gtn μ X Y j i i' (-1)
        ⟨θ₀, by rw [h4, h5 i' hi, mul_zero, add_zero]; exact hc⟩
      filter_upwards [h8, h9] with θ h8 h9 _ using ⟨h8, h9⟩
  filter_upwards [h6, h7] with θ h6 h7
  rw [zero_mul, add_zero] at h6
  exact ⟨h6, h7⟩

/-- The generic conditions on the weights: the products `E W_read^ℓ`, `W_write^k W_read^ℓ` and
`W_write^ℓ D` satisfy `ProdGood_gtn`, and the square submatrices of the weights are invertible. -/
private def Good_gtn (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) : Prop :=
  (∀ ℓ, ProdGood_gtn (E * R ℓ)) ∧ (∀ k ℓ, ProdGood_gtn (W k * R ℓ)) ∧
    (∀ ℓ, ProdGood_gtn (W ℓ * D)) ∧
    (∀ (ℓ : Fin L) (c : d ↪ hid ℓ), IsUnit ((R ℓ).submatrix id c).det) ∧
      (∀ c : d ↪ dOut, IsUnit (D.submatrix id c).det) ∧
      (∀ ρ : d ↪ dIn, IsUnit (E.submatrix ρ id).det) ∧
      (∀ (ℓ : Fin L) (ρ : d ↪ hid ℓ), IsUnit ((W ℓ).submatrix ρ id).det)

omit [Nonempty T] in
/-- Helper: almost all weights satisfy the generic conditions. -/
private theorem ae_good_gtn (hd : 1 ≤ Fintype.card d)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Good_gtn (hid := hid) θ.E θ.read θ.write θ.D := by
  classical
  let lE : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ] Matrix dIn d ℝ :=
    { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lD : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ] Matrix d dOut ℝ :=
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lR : ∀ ℓ, Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ]
      Matrix d (hid ℓ) ℝ := fun ℓ =>
    { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lW : ∀ ℓ, Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ]
      Matrix (hid ℓ) d ℝ := fun ℓ =>
    { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : ∀ᵐ θ ∂μ, ∀ ℓ, ProdGood_gtn (lE θ * lR ℓ θ) := by
    refine ae_all_iff.2 fun ℓ => ae_prodGood_gtn hd μ lE (lR ℓ) fun i => ?_
    refine ⟨⟨fun _ _ => 1, fun k _ i' => if (⟨k, i'⟩ : Σ ℓ, hid ℓ) = ⟨ℓ, i⟩ then 1 else 0, 0, 0⟩,
      fun _ _ => rfl, fun a => ite_eq_left rfl, fun i' hi a => ite_eq_right fun h => hi ?_⟩
    exact (sigma_mk_injective h).symm
  have h2 : ∀ᵐ θ ∂μ, ∀ k ℓ, ProdGood_gtn (lW k θ * lR ℓ θ) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun ℓ =>
      ae_prodGood_gtn hd μ (lW k) (lR ℓ) fun i => ?_
    refine ⟨⟨0, fun k _ i' => if (⟨k, i'⟩ : Σ ℓ, hid ℓ) = ⟨ℓ, i⟩ then 1 else 0,
      fun _ _ _ => 1, 0⟩,
      fun _ _ => rfl, fun a => ite_eq_left rfl, fun i' hi a => ite_eq_right fun h => hi ?_⟩
    exact (sigma_mk_injective h).symm
  have h3 : ∀ᵐ θ ∂μ, ∀ ℓ, ProdGood_gtn (lW ℓ θ * lD θ) := by
    refine ae_all_iff.2 fun ℓ => ae_prodGood_gtn hd μ (lW ℓ) lD fun i => ?_
    exact ⟨⟨0, 0, fun _ _ _ => 1, fun _ i' => if i' = i then 1 else 0⟩,
      fun _ _ => rfl, fun a => ite_eq_left rfl, fun i' hi a => ite_eq_right fun h => hi h.symm⟩
  filter_upwards [h1, h2, h3, ae_isUnit_det_submatrix μ] with θ h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ### The `tanh` network of the hidden units -/

/-- The network on the hidden units `(ℓ, i)`: `a k` is the factor of `x E` in the hidden state `k`,
and `m k ℓ` the factor of the output of layer `ℓ` in the hidden state `k`. -/
private def net_gtn {n : ℕ} (e : Fin n ≃ dOut) (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) (a : Fin (L + 1) → ℝ)
    (m : Fin (L + 1) → Fin L → ℝ) (hm : ∀ k ℓ, m k ℓ ≠ 0 → ℓ.castSucc < k)
    (hp : ∀ u : (Σ ℓ, hid ℓ), (∃ i, a u.1.castSucc * (E * R u.1) i u.2 ≠ 0) ∨
      ∃ v : (Σ ℓ, hid ℓ), m u.1.castSucc v.1 * (W v.1 * R u.1) v.2 u.2 ≠ 0) :
    TanhNet dIn n (Σ ℓ, hid ℓ) where
  ωIn u i := a u.1.castSucc * (E * R u.1) i u.2
  ω u v := m u.1.castSucc v.1 * (W v.1 * R u.1) v.2 u.2
  θ _ := 0
  c _ := 0
  out u r := m (Fin.last L) u.1 * (W u.1 * D) u.2 (e r)
  lvl u := u.1
  lt_of_edge _ _ h := Fin.castSucc_lt_castSucc_iff.1 (hm _ _ (left_ne_zero_of_mul h))
  parent := hp

/-- The function of the hidden unit `u = (ℓ, i)` at the input whose rows are all `x`. -/
private noncomputable def phi_gtn (M : Fin L → Matrix d d ℝ)
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    (u : Σ ℓ, hid ℓ) (x : dIn → ℝ) : ℝ :=
  Real.tanh ((hidden (Arch.mlp Real.tanh id hid) M θ (Matrix.of fun _ => x) u.1.castSucc
    * θ.read u.1) t₀ u.2)

/-- The row `t₀` of the hidden state `k` is `a k` times `x E` plus the outputs of the layers `ℓ`
with the factors `m k ℓ`. -/
private def RowForm_gtn (M : Fin L → Matrix d d ℝ)
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T)
    (a : Fin (L + 1) → ℝ) (m : Fin (L + 1) → Fin L → ℝ) : Prop :=
  ∀ x k b, hidden (Arch.mlp Real.tanh id hid) M θ (Matrix.of fun _ => x) k t₀ b
    = a k * (∑ i, x i * θ.E i b) + ∑ ℓ, m k ℓ * ∑ j, phi_gtn M θ t₀ ⟨ℓ, j⟩ x * θ.write ℓ j b

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the hidden state `k` times a matrix, in the form of the sum over the parents. -/
private theorem hidden_mul_gtn {M : Fin L → Matrix d d ℝ}
    {θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut} {t₀ : T}
    {a : Fin (L + 1) → ℝ} {m : Fin (L + 1) → Fin L → ℝ} (h : RowForm_gtn M θ t₀ a m)
    {n : Type} (N : Matrix d n ℝ) (x : dIn → ℝ) (k : Fin (L + 1)) (i : n) :
    (hidden (Arch.mlp Real.tanh id hid) M θ (Matrix.of fun _ => x) k * N) t₀ i
      = ∑ j, a k * (θ.E * N) j i * x j
        + ∑ v : (Σ ℓ, hid ℓ), m k v.1 * (θ.write v.1 * N) v.2 i * phi_gtn M θ t₀ v x := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [h x k, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  · simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the functions of the hidden units are the functions of the nodes of the network. -/
private theorem isNodeMap_gtn {M : Fin L → Matrix d d ℝ}
    {θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut} {t₀ : T}
    {a : Fin (L + 1) → ℝ} {m : Fin (L + 1) → Fin L → ℝ} (h : RowForm_gtn M θ t₀ a m)
    {n : ℕ} (e : Fin n ≃ dOut) (hm) (hp) :
    (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D a m hm hp).IsNodeMap (phi_gtn M θ t₀) := by
  intro u x
  rw [phi_gtn, hidden_mul_gtn h (θ.read u.1) x u.1.castSucc u.2]
  congr 1
  exact (add_zero _).symm

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the row `t₀` of the output is a linear function of `x` plus the network. -/
private theorem eval_gtn {M : Fin L → Matrix d d ℝ}
    {θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut} {t₀ : T}
    {a : Fin (L + 1) → ℝ} {m : Fin (L + 1) → Fin L → ℝ} (h : RowForm_gtn M θ t₀ a m)
    {n : ℕ} (e : Fin n ≃ dOut) (hm) (hp) (x : dIn → ℝ) (r : Fin n) :
    eval (Arch.mlp Real.tanh id hid) M θ (Matrix.of fun _ => x) t₀ (e r)
      = ∑ i, a (Fin.last L) * (θ.E * θ.D) i (e r) * x i
        + (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D a m hm hp).output
            (phi_gtn M θ t₀) x r := by
  have h1 := hidden_mul_gtn h θ.D x (Fin.last L) (e r)
  refine h1.trans (congrArg₂ (· + ·) rfl ?_)
  exact (zero_add _).symm

omit [Fintype T] [Nonempty T] [Fintype dOut] in
/-- Helper: the hidden states of the residual network. -/
private theorem rowForm_residual_gtn
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T) :
    RowForm_gtn 1 θ t₀ (fun _ => 1) (fun k ℓ => if ℓ.castSucc < k then 1 else 0) := by
  intro x k b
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

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the hidden states of the skipless network. -/
private theorem rowForm_skipless_gtn
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T) :
    RowForm_gtn 0 θ t₀ (fun k => if k = 0 then 1 else 0)
      (fun k ℓ => if k = ℓ.succ then 1 else 0) := by
  intro x k b
  induction k using Fin.cases with
  | zero =>
    rw [hidden_zero, Matrix.mul_apply]
    simp [(Fin.succ_ne_zero _).symm]
  | succ ℓ =>
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    dsimp only
    rw [ite_eq_right (Fin.succ_ne_zero ℓ), zero_mul, zero_add, Finset.sum_eq_single ℓ,
      ite_eq_left rfl, one_mul, Matrix.mul_apply]
    · rfl
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Fin.succ_injective _ h).symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ ℓ) h


/-! ### Permutations and signs of rows and columns -/

/-- The rows of `X`, permuted by `p` and with the signs `σ`. -/
private def rowS_gtn {m n : Type} (σ : m → ℝ) (p : m ≃ m) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i a => σ i * X (p i) a

/-- The columns of `X`, permuted by `p` and with the signs `σ`. -/
private def colS_gtn {m n : Type} (σ : n → ℝ) (p : n ≃ n) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun a i => σ i * X a (p i)

/-- Helper: signed permuted columns of a product. -/
private theorem mul_colS_gtn {l m n : Type} [Fintype m] (σ : n → ℝ) (p : n ≃ n)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (X * colS_gtn σ p Y) j i = σ i * (X * Y) j (p i) := by
  simp only [Matrix.mul_apply, colS_gtn, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: signed permuted rows of a product. -/
private theorem rowS_mul_gtn {l m n : Type} [Fintype m] (σ : l → ℝ) (p : l ≃ l)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (rowS_gtn σ p X * Y) j i = σ j * (X * Y) (p j) i := by
  simp only [Matrix.mul_apply, rowS_gtn, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: a sign squares to one. -/
private theorem sign_mul_self_gtn {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Helper: a matrix from its signed permuted columns. -/
private theorem of_colS_gtn {m n : Type} {σ : n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : n ≃ n)
    {X Y : Matrix m n ℝ} (h : colS_gtn σ p X = Y) (a : m) (i : n) :
    X a (p i) = σ i * Y a i := by
  rw [← h]
  show X a (p i) = σ i * (σ i * X a (p i))
  rw [← mul_assoc, sign_mul_self_gtn (hσ i), one_mul]

/-- Helper: the same for signed permuted rows. -/
private theorem of_rowS_gtn {m n : Type} {σ : m → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : m ≃ m)
    {X Y : Matrix m n ℝ} (h : rowS_gtn σ p X = Y) (i : m) (a : n) :
    X (p i) a = σ i * Y i a := by
  rw [← h]
  show X (p i) a = σ i * (σ i * X (p i) a)
  rw [← mul_assoc, sign_mul_self_gtn (hσ i), one_mul]

/-! ### What the isomorphism of the networks says about the weights -/

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: two weights with the same function whose networks of hidden units are regular. The
linear parts agree, and the other products agree up to a bijection `π` of the hidden units and the
signs `s`. -/
private theorem products_gtn (hVB : VlacicBolcskeiTanh) [Nonempty dIn] {M : Fin L → Matrix d d ℝ}
    {θ θ' : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut} {t₀ : T}
    {a : Fin (L + 1) → ℝ} {m : Fin (L + 1) → Fin L → ℝ} (h : RowForm_gtn M θ t₀ a m)
    (h' : RowForm_gtn M θ' t₀ a m) {n : ℕ} (e : Fin n ≃ dOut) (hm) (hp) (hp')
    (hreg : (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D a m hm hp).Regular)
    (hreg' : (net_gtn (hid := hid) e θ'.E θ'.read θ'.write θ'.D a m hm hp').Regular)
    (heq : eval (Arch.mlp Real.tanh id hid) M θ = eval (Arch.mlp Real.tanh id hid) M θ') :
    (∀ i r, a (Fin.last L) * (θ.E * θ.D) i r = a (Fin.last L) * (θ'.E * θ'.D) i r) ∧
    ∃ (π : (Σ ℓ, hid ℓ) ≃ Σ ℓ, hid ℓ) (s : (Σ ℓ, hid ℓ) → ℝ), (∀ u, s u = 1 ∨ s u = -1) ∧
      (∀ u i, a (π u).1.castSucc * (θ'.E * θ'.read (π u).1) i (π u).2
        = s u * (a u.1.castSucc * (θ.E * θ.read u.1) i u.2)) ∧
      (∀ u v, m (π u).1.castSucc (π v).1 * (θ'.write (π v).1 * θ'.read (π u).1) (π v).2 (π u).2
        = s u * (m u.1.castSucc v.1 * (θ.write v.1 * θ.read u.1) v.2 u.2) * s v) ∧
      (∀ w r, m (Fin.last L) (π w).1 * (θ'.write (π w).1 * θ'.D) (π w).2 r
        = s w * (m (Fin.last L) w.1 * (θ.write w.1 * θ.D) w.2 r)) := by
  obtain ⟨h1, π, s, hs, h2, h3, -, -, h4⟩ := iso_of_eq_gtn hVB _ _
    (fun i r => a (Fin.last L) * (θ.E * θ.D) i (e r))
    (fun i r => a (Fin.last L) * (θ'.E * θ'.D) i (e r)) hreg hreg'
    (isNodeMap_gtn h e hm hp) (isNodeMap_gtn h' e hm hp') fun x r => by
      rw [← eval_gtn h, ← eval_gtn h', heq]
  refine ⟨fun i r => ?_, π, s, hs, h2, h3, fun w r => ?_⟩
  · have h5 := h1 i (e.symm r)
    rwa [e.apply_symm_apply] at h5
  · have h5 := h4 w (e.symm r)
    dsimp only [net_gtn] at h5
    rwa [e.apply_symm_apply] at h5

/-! ### The networks at generic weights are regular -/

/-- Helper: no two different columns of a good product agree up to a sign. -/
private theorem ProdGood_gtn.ne_sign {m n : Type} {P : Matrix m n ℝ} (h : ProdGood_gtn P)
    {i i' : n} (hi : i ≠ i') (j : m) {s : ℝ} (hs : s = 1 ∨ s = -1) : P j i ≠ s * P j i' := by
  intro h1
  rcases hs with rfl | rfl
  · exact (h j i).2 i' hi |>.2 (by rw [h1]; ring)
  · exact (h j i).2 i' hi |>.1 (by rw [h1]; ring)

/-- **Residual networks of `tanh` layers without normalization:** there is a set of weights of full
measure in which two weights with the same function differ by one change of basis `G` at all hidden
states and by permutations `π ℓ` and sign flips `s ℓ` of the hidden units. -/
theorem ae_global_tanh_residual (hVB : VlacicBolcskeiTanh) (hd : 1 ≤ Fintype.card d)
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
  have : Nonempty d := Fintype.card_pos_iff.1 hd
  have : Nonempty dIn := Fintype.card_pos_iff.1 (hd.trans hdIn)
  have : Nonempty dOut := Fintype.card_pos_iff.1 (hd.trans hdOut)
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hdOut
  let e := (Fintype.equivFin dOut).symm
  refine ⟨{θ | Good_gtn (hid := hid) θ.E θ.read θ.write θ.D}, ae_good_gtn hd μ, ?_⟩
  intro θ hθ θ' hθ' heq
  -- the network of the hidden units: every hidden state contains `x E` and all earlier layers
  have hm : ∀ (k : Fin (L + 1)) (ℓ : Fin L),
      (if ℓ.castSucc < k then (1 : ℝ) else 0) ≠ 0 → ℓ.castSucc < k := by
    intro k ℓ h
    by_contra h1
    exact h (ite_eq_right h1)
  have hp : ∀ θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut,
      Good_gtn (hid := hid) θ.E θ.read θ.write θ.D → ∀ u : (Σ ℓ, hid ℓ),
      (∃ i, (1 : ℝ) * (θ.E * θ.read u.1) i u.2 ≠ 0) ∨ ∃ v : (Σ ℓ, hid ℓ),
        (if v.1.castSucc < u.1.castSucc then (1 : ℝ) else 0)
          * (θ.write v.1 * θ.read u.1) v.2 u.2 ≠ 0 := by
    intro θ hθ u
    obtain ⟨j⟩ := ‹Nonempty dIn›
    exact Or.inl ⟨j, by rw [one_mul]; exact (hθ.1 u.1 j u.2).1⟩
  -- it is regular at generic weights
  have hreg : ∀ (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut)
      (hθ : Good_gtn (hid := hid) θ.E θ.read θ.write θ.D),
      (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D (fun _ => 1)
        (fun k ℓ => if ℓ.castSucc < k then 1 else 0) hm (hp θ hθ)).Regular := by
    intro θ hθ
    refine ⟨fun u => ⟨u, Relation.ReflTransGen.refl, ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
    · -- the output reads every hidden unit
      show (if u.1.castSucc < Fin.last L then (1 : ℝ) else 0) * (θ.write u.1 * θ.D) u.2 _ ≠ 0
      rw [ite_eq_left (Fin.castSucc_lt_last _), one_mul]
      exact (hθ.2.2.1 u.1 u.2 _).1
    · rintro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ hne s hs ⟨h1, h2, -⟩
      rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hlt
      · -- the unit of the later layer reads the unit of the earlier layer
        have h3 := h2 ⟨ℓ₁, i₁⟩
        simp only [net_gtn, Fin.castSucc_lt_castSucc_iff, lt_irrefl, hlt, ite_false, ite_true,
          zero_mul, one_mul] at h3
        have h4 := (hθ.2.1 ℓ₁ ℓ₂ i₁ i₂).1
        rcases hs with rfl | rfl
        · exact h4 (by linarith)
        · exact h4 (by linarith)
      · -- in one layer the columns of `E W_read` differ up to sign
        obtain ⟨j⟩ := ‹Nonempty dIn›
        have h3 := h1 j
        simp only [net_gtn, one_mul] at h3
        exact (hθ.1 ℓ₁).ne_sign (fun h => hne (by rw [h])) j hs h3
      · have h3 := h2 ⟨ℓ₂, i₂⟩
        simp only [net_gtn, Fin.castSucc_lt_castSucc_iff, lt_irrefl, hlt, ite_false, ite_true,
          zero_mul, one_mul, mul_zero] at h3
        exact (hθ.2.1 ℓ₂ ℓ₁ i₂ i₁).1 h3
  obtain ⟨hED, π, s, hs, h1, h2, h3⟩ := products_gtn hVB (rowForm_residual_gtn θ t₀)
    (rowForm_residual_gtn θ' t₀) e hm (hp θ hθ) (hp θ' hθ') (hreg θ hθ) (hreg θ' hθ') heq
  have hs0 : ∀ u, s u ≠ 0 := by
    intro u h
    have h4 := sign_mul_self_gtn (hs u)
    rw [h, zero_mul] at h4
    exact zero_ne_one h4
  -- the bijection keeps the layers
  have hπ : ∀ u, (π u).1 = u.1 := by
    refine layer_eq_of_lt_iff_gtn π fun u v => ?_
    have h4 := h2 u v
    by_cases huv : v.1 < u.1 <;> by_cases huv' : (π v).1 < (π u).1 <;>
      simp only [Fin.castSucc_lt_castSucc_iff, huv, huv', ite_true, ite_false, one_mul, zero_mul,
        mul_zero, iff_true, iff_false, not_true] at h4 ⊢
    · exact mul_ne_zero (mul_ne_zero (hs0 u) (hθ.2.1 _ _ _ _).1) (hs0 v) h4.symm
    · exact (hθ'.2.1 _ _ _ _).1 h4
  obtain ⟨p, hpπ⟩ := exists_perm_layers_gtn π hπ
  -- the embedding and the readout agree up to one change of basis
  obtain ⟨El, hEl⟩ := exists_left_inverse_gtn θ.E ρ (hθ.2.2.2.2.2.1 ρ)
  obtain ⟨Dr, hDr⟩ := exists_right_inverse_gtn θ.D c (hθ.2.2.2.2.1 c)
  have hED' : θ.E * θ.D = θ'.E * θ'.D := by
    ext i r
    simpa only [one_mul] using hED i r
  obtain ⟨G, hE, hD⟩ := factor_gtn hEl hDr hED'
  refine ⟨G, p, fun ℓ i => s ⟨ℓ, i⟩, fun ℓ i => hs _, hE, fun ℓ => ?_, fun ℓ => ?_, hD⟩
  · -- the reads
    refine of_colS_gtn (fun i => hs ⟨ℓ, i⟩) (p ℓ) (cancel_left_gtn hEl hE ?_)
    ext j i
    have h4 := h1 ⟨ℓ, i⟩ j
    rw [hpπ] at h4
    simp only [one_mul] at h4
    rw [mul_colS_gtn, h4, ← mul_assoc, sign_mul_self_gtn (hs _), one_mul]
  · -- the writes
    refine of_rowS_gtn (fun i => hs ⟨ℓ, i⟩) (p ℓ) (cancel_right_gtn hDr hD ?_)
    ext i r
    have h4 := h3 ⟨ℓ, i⟩ r
    rw [hpπ] at h4
    simp only [Fin.castSucc_lt_last, ite_true, one_mul] at h4
    rw [rowS_mul_gtn, h4, ← mul_assoc, sign_mul_self_gtn (hs _), one_mul]

/-- **Skipless networks of `tanh` layers without normalization:** the same with one change of basis
`G ℓ` at each hidden state, for layers with at least `d_model` hidden units. -/
theorem ae_global_tanh_skipless (hVB : VlacicBolcskeiTanh) (hd : 1 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) (hL : 0 < L)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ 𝒢 : Set (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut), (∀ᵐ θ ∂μ, θ ∈ 𝒢) ∧
      ∀ θ ∈ 𝒢, ∀ θ' ∈ 𝒢,
        eval (Arch.mlp Real.tanh id hid) 0 θ = eval (Arch.mlp Real.tanh id hid) 0 θ' →
        ∃ (G : Fin (L + 1) → GL d ℝ) (π : ∀ ℓ, hid ℓ ≃ hid ℓ) (s : ∀ ℓ, hid ℓ → ℝ),
          (∀ ℓ i, s ℓ i = 1 ∨ s ℓ i = -1) ∧
          θ'.E = θ.E * (G 0 : Matrix d d ℝ) ∧
          (∀ ℓ a i, θ'.read ℓ a (π ℓ i)
            = s ℓ i * ((((G ℓ.castSucc)⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.read ℓ) a i) ∧
          (∀ ℓ i a, θ'.write ℓ (π ℓ i) a = s ℓ i * (θ.write ℓ * (G ℓ.succ : Matrix d d ℝ)) i a) ∧
          θ'.D = (((G (Fin.last L))⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.D := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 hd
  have : Nonempty dIn := Fintype.card_pos_iff.1 (hd.trans hdIn)
  have : Nonempty dOut := Fintype.card_pos_iff.1 (hd.trans hdOut)
  have hne : ∀ ℓ, Nonempty (hid ℓ) := fun ℓ => Fintype.card_pos_iff.1 (hd.trans (hhid ℓ))
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hdOut
  let e := (Fintype.equivFin dOut).symm
  refine ⟨{θ | Good_gtn (hid := hid) θ.E θ.read θ.write θ.D}, ae_good_gtn hd μ, ?_⟩
  intro θ hθ θ' hθ' heq
  -- a layer is the first one, or it has a layer before it
  have hlay : ∀ ℓ : Fin L, ℓ.castSucc = 0 ∨ ∃ k : Fin L, ℓ.castSucc = k.succ := by
    intro ℓ
    rcases Fin.eq_zero_or_eq_succ ℓ.castSucc with h | ⟨k, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, h⟩
  -- the network of the hidden units: `x E` is only in the state `0`, layer `ℓ` in the next state
  have hm : ∀ (k : Fin (L + 1)) (ℓ : Fin L),
      (if k = ℓ.succ then (1 : ℝ) else 0) ≠ 0 → ℓ.castSucc < k := by
    intro k ℓ h
    by_contra h1
    exact h (ite_eq_right fun h2 => h1 (by rw [h2]; exact Fin.castSucc_lt_succ))
  have hp : ∀ θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut,
      Good_gtn (hid := hid) θ.E θ.read θ.write θ.D → ∀ u : (Σ ℓ, hid ℓ),
      (∃ i, (if u.1.castSucc = 0 then (1 : ℝ) else 0) * (θ.E * θ.read u.1) i u.2 ≠ 0) ∨
        ∃ v : (Σ ℓ, hid ℓ), (if u.1.castSucc = v.1.succ then (1 : ℝ) else 0)
          * (θ.write v.1 * θ.read u.1) v.2 u.2 ≠ 0 := by
    intro θ hθ u
    rcases hlay u.1 with h | ⟨k, h⟩
    · obtain ⟨j⟩ := ‹Nonempty dIn›
      exact Or.inl ⟨j, by rw [ite_eq_left h, one_mul]; exact (hθ.1 u.1 j u.2).1⟩
    · obtain ⟨j⟩ := hne k
      exact Or.inr ⟨⟨k, j⟩, by rw [ite_eq_left h, one_mul]; exact (hθ.2.1 k u.1 j u.2).1⟩
  -- it is regular at generic weights
  have hreg : ∀ (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut)
      (hθ : Good_gtn (hid := hid) θ.E θ.read θ.write θ.D),
      (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D (fun k => if k = 0 then 1 else 0)
        (fun k ℓ => if k = ℓ.succ then 1 else 0) hm (hp θ hθ)).Regular := by
    intro θ hθ
    constructor
    · -- every unit leads to the last layer: induction on the number of layers after it
      have h1 : ∀ (n : ℕ) (u : Σ ℓ, hid ℓ), (u.1 : ℕ) + n + 1 = L →
          ∃ w, Relation.ReflTransGen (fun v v' => (net_gtn (hid := hid) e θ.E θ.read θ.write θ.D
            (fun k => if k = 0 then 1 else 0) (fun k ℓ => if k = ℓ.succ then 1 else 0) hm
            (hp θ hθ)).ω v' v ≠ 0) u w ∧ Fin.last L = w.1.succ := by
        intro n
        induction n with
        | zero =>
          intro u hu
          exact ⟨u, Relation.ReflTransGen.refl, Fin.ext (by simp; omega)⟩
        | succ n ih =>
          intro u hu
          obtain ⟨j⟩ := hne ⟨u.1 + 1, by omega⟩
          obtain ⟨w, hw, hw'⟩ := ih ⟨⟨u.1 + 1, by omega⟩, j⟩ (by simp; omega)
          refine ⟨w, Relation.ReflTransGen.head ?_ hw, hw'⟩
          show (if _ then (1 : ℝ) else 0) * (θ.write u.1 * θ.read _) u.2 j ≠ 0
          rw [ite_eq_left (Fin.ext (by simp)), one_mul]
          exact (hθ.2.1 _ _ _ _).1
      intro u
      obtain ⟨w, hw, hw'⟩ := h1 (L - 1 - u.1) u (by omega)
      refine ⟨w, hw, ⟨0, Fintype.card_pos⟩, ?_⟩
      show (if Fin.last L = w.1.succ then (1 : ℝ) else 0) * (θ.write w.1 * θ.D) w.2 _ ≠ 0
      rw [ite_eq_left hw', one_mul]
      exact (hθ.2.2.1 w.1 w.2 _).1
    · rintro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ hne' s hs ⟨h1, h2, -⟩
      simp only [net_gtn] at h1 h2
      by_cases hℓ : ℓ₁ = ℓ₂
      · subst hℓ
        have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h])
        rcases hlay ℓ₁ with h | ⟨k, h⟩
        · -- in the first layer the columns of `E W_read` differ up to sign
          obtain ⟨j⟩ := ‹Nonempty dIn›
          have h3 := h1 j
          simp only [h, ite_true, one_mul] at h3
          exact (hθ.1 ℓ₁).ne_sign hi j hs h3
        · -- in a later layer the columns of `W_write W_read`
          obtain ⟨j⟩ := hne k
          have h3 := h2 ⟨k, j⟩
          simp only [h, ite_true, one_mul] at h3
          exact (hθ.2.1 k ℓ₁).ne_sign hi j hs h3
      · -- units of different layers have different parents
        have hℓ' : ℓ₁.castSucc ≠ ℓ₂.castSucc := fun h => hℓ (Fin.castSucc_injective _ h)
        rcases hlay ℓ₁ with h | ⟨k, h⟩
        · obtain ⟨j⟩ := ‹Nonempty dIn›
          have h3 := h1 j
          simp only [h, h ▸ hℓ'.symm, ite_true, ite_false, one_mul, zero_mul, mul_zero] at h3
          exact (hθ.1 ℓ₁ j i₁).1 h3
        · obtain ⟨j⟩ := hne k
          have h3 := h2 ⟨k, j⟩
          simp only [h, h ▸ hℓ'.symm, ite_true, ite_false, one_mul, zero_mul, mul_zero] at h3
          exact (hθ.2.1 k ℓ₁ j i₁).1 h3
  obtain ⟨-, π, s, hs, h1, h2, h3⟩ := products_gtn hVB (rowForm_skipless_gtn θ t₀)
    (rowForm_skipless_gtn θ' t₀) e hm (hp θ hθ) (hp θ' hθ') (hreg θ hθ) (hreg θ' hθ') heq
  have hs0 : ∀ u, s u ≠ 0 := by
    intro u h
    have h4 := sign_mul_self_gtn (hs u)
    rw [h, zero_mul] at h4
    exact zero_ne_one h4
  -- the bijection keeps the layers, one layer after the other
  have hπ' : ∀ (n : ℕ) (u : Σ ℓ, hid ℓ), (u.1 : ℕ) = n → (π u).1 = u.1 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      obtain ⟨j⟩ := ‹Nonempty dIn›
      have h4 := h1 u j
      have h5 : u.1.castSucc = 0 := Fin.ext (by simpa using hu)
      by_cases h6 : (π u).1.castSucc = 0
      · exact Fin.castSucc_injective _ (h6.trans h5.symm)
      · rw [ite_eq_left h5, ite_eq_right h6, zero_mul, one_mul] at h4
        exact absurd h4.symm (mul_ne_zero (hs0 u) (hθ.1 _ _ _).1)
    | succ n ih =>
      intro u hu
      obtain ⟨j⟩ := hne ⟨n, by omega⟩
      have h4 := h2 u ⟨⟨n, by omega⟩, j⟩
      have h5 : u.1.castSucc = Fin.succ ⟨n, by omega⟩ := Fin.ext (by simpa using hu)
      have h7 := ih ⟨⟨n, by omega⟩, j⟩ rfl
      by_cases h6 : (π u).1.castSucc = (π ⟨⟨n, by omega⟩, j⟩).1.succ
      · rw [h7] at h6
        exact Fin.castSucc_injective _ (h6.trans h5.symm)
      · rw [ite_eq_left h5, ite_eq_right h6, zero_mul, one_mul] at h4
        exact absurd h4.symm (mul_ne_zero (mul_ne_zero (hs0 u) (hθ.2.1 _ _ _ _).1) (hs0 _))
  obtain ⟨p, hpπ⟩ := exists_perm_layers_gtn π fun u => hπ' _ u rfl
  -- the products of consecutive weights agree, after the permutations and the signs
  let R : ∀ ℓ, Matrix d (hid ℓ) ℝ := fun ℓ =>
    colS_gtn (fun i => s ⟨ℓ, i⟩) (p ℓ) (θ'.read ℓ)
  let W : ∀ ℓ, Matrix (hid ℓ) d ℝ := fun ℓ =>
    rowS_gtn (fun i => s ⟨ℓ, i⟩) (p ℓ) (θ'.write ℓ)
  have hfirst : ∀ ℓ : Fin L, ℓ.castSucc = 0 → θ.E * θ.read ℓ = θ'.E * R ℓ := by
    intro ℓ hℓ
    ext j i
    have h4 := h1 ⟨ℓ, i⟩ j
    rw [hpπ] at h4
    simp only [hℓ, ite_true, one_mul] at h4
    rw [mul_colS_gtn, h4, ← mul_assoc, sign_mul_self_gtn (hs _), one_mul]
  have hmid : ∀ k ℓ : Fin L, ℓ.castSucc = k.succ → θ.write k * θ.read ℓ = W k * R ℓ := by
    intro k ℓ hℓ
    ext j i
    have h4 := h2 ⟨ℓ, i⟩ ⟨k, j⟩
    rw [hpπ, hpπ] at h4
    simp only [hℓ, ite_true, one_mul] at h4
    rw [rowS_mul_gtn, mul_colS_gtn, h4]
    have h5 := sign_mul_self_gtn (hs ⟨ℓ, i⟩)
    have h6 := sign_mul_self_gtn (hs ⟨k, j⟩)
    linear_combination (-(θ.write k * θ.read ℓ) j i) * (s ⟨k, j⟩ * s ⟨k, j⟩) * h5
      - (θ.write k * θ.read ℓ) j i * h6
  have hlast : ∀ ℓ : Fin L, Fin.last L = ℓ.succ → θ.write ℓ * θ.D = W ℓ * θ'.D := by
    intro ℓ hℓ
    ext i r
    have h4 := h3 ⟨ℓ, i⟩ r
    rw [hpπ] at h4
    simp only [hℓ, ite_true, one_mul] at h4
    rw [rowS_mul_gtn, h4, ← mul_assoc, sign_mul_self_gtn (hs _), one_mul]
  -- the factors have rank `d`
  obtain ⟨El, hEl⟩ := exists_left_inverse_gtn θ.E ρ (hθ.2.2.2.2.2.1 ρ)
  obtain ⟨Dr, hDr⟩ := exists_right_inverse_gtn θ.D c (hθ.2.2.2.2.1 c)
  have hWl : ∀ ℓ, ∃ Wl : Matrix d (hid ℓ) ℝ, Wl * θ.write ℓ = 1 := by
    intro ℓ
    obtain ⟨ρ'⟩ := Function.Embedding.nonempty_of_card_le (hhid ℓ)
    exact exists_left_inverse_gtn _ ρ' (hθ.2.2.2.2.2.2 ℓ ρ')
  have hRr : ∀ ℓ, ∃ Rr : Matrix (hid ℓ) d ℝ, θ.read ℓ * Rr = 1 := by
    intro ℓ
    obtain ⟨c'⟩ := Function.Embedding.nonempty_of_card_le (hhid ℓ)
    exact exists_right_inverse_gtn _ c' (hθ.2.2.2.1 ℓ c')
  -- one change of basis at each hidden state `k`: the matrices before and after it
  have hG : ∀ k : Fin (L + 1), ∃ G : GL d ℝ, (k = 0 → θ'.E = θ.E * (G : Matrix d d ℝ)) ∧
      (∀ ℓ : Fin L, k = ℓ.succ → W ℓ = θ.write ℓ * (G : Matrix d d ℝ)) ∧
      (∀ ℓ : Fin L, k = ℓ.castSucc → R ℓ = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.read ℓ) ∧
      (k = Fin.last L → θ'.D = ((G⁻¹ : GL d ℝ) : Matrix d d ℝ) * θ.D) := by
    intro k
    rcases Fin.eq_zero_or_eq_succ k with hk | ⟨ℓ, hk⟩ <;>
      rcases Fin.eq_castSucc_or_eq_last k with ⟨ℓ', hk'⟩ | hk'
    · -- the state `0`, before the first read
      obtain ⟨Rr, hRr'⟩ := hRr ℓ'
      obtain ⟨G, hG1, hG2⟩ := factor_gtn hEl hRr' (hfirst ℓ' (hk'.symm.trans hk))
      refine ⟨G, fun _ => hG1, fun ℓ h => absurd (hk.symm.trans h).symm (Fin.succ_ne_zero ℓ),
        fun ℓ h => ?_, fun h => absurd (hk'.symm.trans h) (Fin.castSucc_lt_last ℓ').ne⟩
      obtain rfl := Fin.castSucc_injective _ (hk'.symm.trans h)
      exact hG2
    · -- `0` is not the last state, because there is a layer
      have h4 := congrArg Fin.val (hk.symm.trans hk')
      simp only [Fin.val_zero, Fin.val_last] at h4
      omega
    · -- a state between two layers
      obtain ⟨Wl, hWl'⟩ := hWl ℓ
      obtain ⟨Rr, hRr'⟩ := hRr ℓ'
      obtain ⟨G, hG1, hG2⟩ := factor_gtn hWl' hRr' (hmid ℓ ℓ' (hk'.symm.trans hk))
      refine ⟨G, fun h => absurd (hk.symm.trans h) (Fin.succ_ne_zero ℓ), fun ℓ₁ h => ?_,
        fun ℓ₁ h => ?_, fun h => absurd (hk'.symm.trans h) (Fin.castSucc_lt_last ℓ').ne⟩
      · obtain rfl := Fin.succ_injective _ (hk.symm.trans h)
        exact hG1
      · obtain rfl := Fin.castSucc_injective _ (hk'.symm.trans h)
        exact hG2
    · -- the last state, before the readout
      obtain ⟨Wl, hWl'⟩ := hWl ℓ
      obtain ⟨G, hG1, hG2⟩ := factor_gtn hWl' hDr (hlast ℓ (hk'.symm.trans hk))
      refine ⟨G, fun h => absurd (hk.symm.trans h) (Fin.succ_ne_zero ℓ), fun ℓ₁ h => ?_,
        fun ℓ₁ h => absurd (h.symm.trans hk') (Fin.castSucc_lt_last ℓ₁).ne, fun _ => hG2⟩
      obtain rfl := Fin.succ_injective _ (hk.symm.trans h)
      exact hG1
  choose G hGE hGW hGR hGD using hG
  exact ⟨G, p, fun ℓ i => s ⟨ℓ, i⟩, fun ℓ i => hs _, hGE 0 rfl,
    fun ℓ => of_colS_gtn (fun i => hs ⟨ℓ, i⟩) (p ℓ) (hGR _ ℓ rfl),
    fun ℓ => of_rowS_gtn (fun i => hs ⟨ℓ, i⟩) (p ℓ) (hGW _ ℓ rfl), hGD _ rfl⟩

end Skips
