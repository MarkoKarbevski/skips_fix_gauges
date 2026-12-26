import Diffusion.Basis.LayerNorm
import Diffusion.Gains.Symmetries

/-!
# Free modulation under LayerNorm: the linear algebra

Paper, the proof of Proposition 11. Under LayerNorm a layer sees a hidden state only through `h P`,
with `P = centering d`, so the equations of a flat direction hold only up to `P`, that is, up to a
matrix whose rows are all equal. Here are the steps that compare the timesteps, for one matrix at a
time, and the generic conditions that they need.

* `ThreeRows`, `GoodRows`, `InvIndep`: the generic conditions on a matrix, on the scales or gates of
  the timesteps, and on the columns of the values.
* `diagonals_all`: Lemma 10 at all timesteps. `values_const`: the values of a head.
* `eq_zero_of_centering_anti`: three timesteps leave no change of basis.
* `ReadRigid`: what the proof uses of the matrix that reads; `readRigid_bot`, `readRigid_unitPair`,
  `readRigid_valuePair`: the layers without symmetries, with gated units, and with normalized
  queries and keys. `writes_eq`: the matrix that writes.
* `generically_threeRows`, `generically_readRigid_bot`, `generically_readRigid_unitPair`,
  `generically_readRigid_valuePair`: the conditions hold at generic points.
-/

namespace Diffusion

open Matrix Skips
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {d n r w ι : Type*} [Fintype d] [DecidableEq d]

/-! ### Matrices with equal rows -/

/-- `P M = 0` says that all rows of `M` are equal. -/
theorem row_eq_of_centering_mul {M : Matrix d n ℝ} (h : centering d * M = 0) (i j : d) (k : n) :
    M i k = M j k := by
  -- each entry of the column `k` is the mean of the column
  have key : ∀ i, M i k = (Fintype.card d : ℝ)⁻¹ * ∑ l, M l k := by
    intro i
    have h1 := congrFun (congrFun h i) k
    rw [centering, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply] at h1
    simp only [Matrix.of_apply, one_mul, smul_eq_mul, Matrix.zero_apply] at h1
    linarith
  rw [key i, key j]

/-- `P = I - 𝟏 𝟏^⊤/d` is symmetric. -/
theorem transpose_centering : (centering d)ᵀ = centering d := by
  rw [centering, transpose_sub, transpose_smul, transpose_one]
  rfl

/-- An equation up to `P` holds for every choice of the columns. -/
private theorem centering_mul_cols {κ : Type*} {M N : Matrix d n ℝ}
    (h : centering d * M = centering d * N) (f : κ → n) {K : Matrix d κ ℝ}
    (hK : ∀ i k, K i k = M i (f k) - N i (f k)) : centering d * K = 0 := by
  have h1 : centering d * (M - N) = 0 := by rw [Matrix.mul_sub, h, sub_self]
  have h2 : K = (M - N).submatrix id f := Matrix.ext hK
  rw [h2]
  ext i k
  exact congrFun (congrFun h1 i) (f k)

/-! ### The generic conditions -/

/-- **Any three rows of `Z` are linearly independent.** -/
def ThreeRows (Z : Matrix d n ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![Z i, Z j, Z k]

/-- **The scales `s_t` of the timesteps have no zero entry,** and the ratios of the entries of two
of them are pairwise different. -/
structure GoodRows (s : ι → d → ℝ) : Prop where
  ne_zero : ∀ t i, s t i ≠ 0
  ratio : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ i j, i ≠ j → s t₂ i / s t₁ i ≠ s t₂ j / s t₁ j

/-- **The columns of `E` and the columns `1/u₁` and `1/u₂` are linearly independent,** without the
denominators. -/
def InvIndep [Fintype n] (E : Matrix d n ℝ) (u₁ u₂ : d → ℝ) : Prop :=
  ∀ (v : n → ℝ) (a b : ℝ),
    (∀ i, (E *ᵥ v) i * (u₁ i * u₂ i) + a * u₂ i + b * u₁ i = 0) → v = 0 ∧ a = 0 ∧ b = 0

/-! ### Several timesteps -/

/-- **Lemma 10 at all timesteps:** the scales move by one rescaling `l`. -/
theorem diagonals_all [Nontrivial ι] (hd : 4 ≤ Fintype.card d) {Z Z' : Matrix d n ℝ}
    (hZ : ThreeRows Z) {s s' : ι → d → ℝ} (hs : GoodRows s)
    (e : ∀ t, centering d * (diagonal (s' t) * Z + diagonal (s t) * Z') = 0) :
    ∃ l : d → ℝ, (∀ t, s' t = l * s t) ∧ Z' = -(diagonal l * Z) := by
  obtain ⟨t₁, t₂, ht⟩ := exists_pair_ne ι
  -- `diagonals` for `t₁` and any other timestep
  have h : ∀ t, t₁ ≠ t → ∃ l : d → ℝ, s' t₁ = l * s t₁ ∧ s' t = l * s t
      ∧ Z' = -(diagonal l * Z) := fun t h =>
    diagonals hd hZ (hs.ne_zero t₁) (hs.ne_zero t) (hs.ratio t₁ t h) (e t₁) (e t)
  obtain ⟨l, hl₁, -, hZ'⟩ := h t₂ ht
  refine ⟨l, fun t => ?_, hZ'⟩
  rcases eq_or_ne t₁ t with rfl | h'
  · exact hl₁
  · obtain ⟨l', h1, h2, -⟩ := h t h'
    have h3 : l' = l := funext fun i =>
      mul_right_cancel₀ (hs.ne_zero t₁ i) (congrFun (h1.symm.trans hl₁) i)
    rw [h2, h3]

/-- **The values of a head at several timesteps:** the matrices `Z_t` of the symmetry are the same
at all of them. -/
theorem values_const [Fintype n] [Nontrivial ι] [Nonempty d] {E E' : Matrix d n ℝ}
    {s s' : ι → d → ℝ} {l : d → ℝ} (hs : ∀ t i, s t i ≠ 0) (hl : ∀ t, s' t = l * s t)
    (hE : ∀ t₁ t₂, t₁ ≠ t₂ → InvIndep E (s t₁) (s t₂)) {Z : ι → Matrix n n ℝ}
    (e : ∀ t, centering d
      * (diagonal (s' t) * E + diagonal (s t) * E' - diagonal (s t) * (E * Z t)) = 0) :
    (∀ t t', Z t = Z t') ∧ ∀ t, E' = E * Z t - diagonal l * E := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  -- all rows are equal to one row `c_t`
  obtain ⟨c, hc⟩ : ∃ c : ι → n → ℝ, ∀ t i k,
      (l i * E i k + E' i k - (E * Z t) i k) * s t i = c t k := by
    refine ⟨fun t => (diagonal (s' t) * E + diagonal (s t) * E' - diagonal (s t) * (E * Z t)) i₀,
      fun t i k => ?_⟩
    show _ = (diagonal (s' t) * E + diagonal (s t) * E' - diagonal (s t) * (E * Z t)) i₀ k
    rw [← row_eq_of_centering_mul (e t) i i₀ k, hl t]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Pi.mul_apply]
    ring
  -- compare two timesteps
  have key : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ k, (∀ k', Z t₁ k' k = Z t₂ k' k) ∧ c t₁ k = 0 := by
    intro t₁ t₂ ht k
    obtain ⟨h1, h2, -⟩ := hE t₁ t₂ ht (fun k' => Z t₁ k' k - Z t₂ k' k) (c t₁ k) (-c t₂ k)
      fun i => by
        have h1 : (E *ᵥ fun k' => Z t₁ k' k - Z t₂ k' k) i = (E * Z t₁) i k - (E * Z t₂) i k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
        rw [h1]
        linear_combination s t₁ i * hc t₂ i k - s t₂ i * hc t₁ i k
    exact ⟨fun k' => sub_eq_zero.1 (congrFun h1 k'), h2⟩
  have hc0 : ∀ t k, c t k = 0 := fun t k => by
    obtain ⟨t', ht⟩ := exists_ne t
    exact (key t t' ht.symm k).2
  refine ⟨fun t t' => ?_, fun t => ?_⟩
  · rcases eq_or_ne t t' with rfl | h
    · rfl
    · ext k' k
      exact (key t t' h k).1 k'
  · ext i k
    have h1 := hc t i k
    rw [hc0] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (hs t i)
    rw [Matrix.sub_apply, Matrix.diagonal_mul]
    linarith

/-- **No change of basis:** if `P ([s'_t] + [s_t] Z + Ξ [s_t]) = 0` at all timesteps, with an
antisymmetric matrix `Ξ`, and any three of the vectors `(s_{t,i})_t` are independent, then `Ξ = 0`.
-/
theorem eq_zero_of_centering_anti (hd : 3 ≤ Fintype.card d) {Ξ Z : Matrix d d ℝ} (hΞ : Ξᵀ = -Ξ)
    {s s' : ι → d → ℝ} (hs : ThreeRows (Matrix.of fun i t => s t i))
    (e : ∀ t, centering d * (diagonal (s' t) + diagonal (s t) * Z + Ξ * diagonal (s t)) = 0) :
    Ξ = 0 := by
  -- off the diagonal all entries of a column of `Ξ` are equal
  have h1 : ∀ i i' k, i ≠ i' → i ≠ k → i' ≠ k → Ξ i k = Ξ i' k := by
    intro i i' k hii hik hik'
    have h2 := Fintype.linearIndependent_iff.1 (hs i i' k hii hik hik')
      ![Z i k, -Z i' k, Ξ i k - Ξ i' k] (by
        funext t
        have h3 := row_eq_of_centering_mul (e t) i i' k
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.diagonal_apply_ne _ hik, Matrix.diagonal_apply_ne _ hik'] at h3
        simp only [Fin.sum_univ_three, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
          Matrix.of_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination h3) 2
    exact sub_eq_zero.1 h2
  have h2 : ∀ i k, Ξ i k = -Ξ k i := fun i k => by
    have h := congrFun (congrFun hΞ k) i
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  ext i k
  rw [Matrix.zero_apply]
  by_cases hik : i = k
  · subst hik
    linarith [h2 i i]
  · -- a third index `l`: `Ξ_ik = Ξ_lk = -Ξ_kl = -Ξ_il = Ξ_li = Ξ_ki = -Ξ_ik`
    obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, k} : Finset d) := by
      by_contra h
      push Not at h
      have h3 : (Finset.univ : Finset d).card ≤ ({i, k} : Finset d).card :=
        Finset.card_le_card fun l _ => h l
      have h4 : ({i, k} : Finset d).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ] at h3
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have a1 := h1 i l k (Ne.symm hl.1) hik hl.2
    have a2 := h1 k i l (Ne.symm hik) (Ne.symm hl.2) (Ne.symm hl.1)
    have a3 := h1 l k i hl.2 hl.1 (Ne.symm hik)
    linarith [h2 l k, h2 i l, h2 k i]

/-- **The matrix that writes:** with one symmetry `X` at all timesteps, the gates move by one
rescaling. -/
theorem writes_eq [Fintype w] [Nontrivial ι] (hd : 4 ≤ Fintype.card d) {V V' : Matrix w d ℝ}
    (hV : ThreeRows Vᵀ) {g g' : ι → d → ℝ} (hg : GoodRows g) {X : Matrix w w ℝ}
    (e : ∀ t, (V' * diagonal (g t) + V * diagonal (g' t)) * centering d
      = -(X * (V * diagonal (g t))) * centering d) :
    ∃ l : d → ℝ, (∀ t, g' t = l * g t) ∧ V' = -(X * V) - V * diagonal l := by
  obtain ⟨l, hl, h⟩ := diagonals_all hd (Z := Vᵀ) (Z' := (V' + X * V)ᵀ) hV hg (s' := g') fun t => by
    have h1 : (V' * diagonal (g t) + V * diagonal (g' t) + X * (V * diagonal (g t)))
        * centering d = 0 := by rw [Matrix.add_mul, e t, ← Matrix.add_mul, neg_add_cancel,
          Matrix.zero_mul]
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, transpose_centering, Matrix.transpose_zero] at h2
    rw [← h2]
    congr 1
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  refine ⟨l, hl, ?_⟩
  have h1 := congrArg Matrix.transpose h
  rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose] at h1
  rw [sub_eq_add_neg, ← h1]
  abel

/-! ### The matrix that reads -/

/-- **What the proof uses of the matrix `W` that reads,** at the scales `s_t` of the timesteps: if
the direction `(s'_t, W')` of the scales and of `W` is, up to `P`, a layer symmetry at every
timestep, then it is the same symmetry `X` at all of them, and `(s'_t, W' - W X)` is a rescaling. -/
def ReadRigid [Fintype r] (alg : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ)) (W : Matrix d r ℝ)
    (s : ι → d → ℝ) : Prop :=
  ∀ (s' : ι → d → ℝ) (W' : Matrix d r ℝ) (X : ι → Matrix r r ℝ × Matrix w w ℝ),
    (∀ t, X t ∈ alg) →
    (∀ t, centering d * (diagonal (s' t) * W + diagonal (s t) * W')
      = centering d * (diagonal (s t) * (W * (X t).1))) →
    (∀ t t', X t = X t') ∧ ∃ l : d → ℝ, (∀ t, s' t = l * s t)
      ∧ ∀ t, W' = W * (X t).1 - diagonal l * W

/-- **Layers without symmetries,** `tanh` and GELU. -/
theorem readRigid_bot [Fintype r] [Nontrivial ι] (hd : 4 ≤ Fintype.card d) {W : Matrix d r ℝ}
    (hW : ThreeRows W) {s : ι → d → ℝ} (hs : GoodRows s) :
    ReadRigid (⊥ : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ)) W s := by
  intro s' W' X hX e
  have h0 : ∀ t, X t = 0 := fun t => (Submodule.mem_bot ℝ).1 (hX t)
  obtain ⟨l, hl, h⟩ := diagonals_all hd hW hs (s' := s') (Z' := W') fun t => by
    rw [e t, h0 t, Prod.fst_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  refine ⟨fun t t' => by rw [h0, h0], l, hl, fun t => ?_⟩
  rw [h0 t, Prod.fst_zero, Matrix.mul_zero, zero_sub, h]

/-- **Layers with gated units,** SwiGLU and GeGLU: the gate columns do not move, and give the
rescaling; the value columns give the symmetry of every unit. -/
theorem readRigid_unitPair {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial ι]
    (hd : 4 ≤ Fintype.card d) {W : Matrix d (m ⊕ m) ℝ} (hW : ThreeRows (W.submatrix id Sum.inl))
    {s : ι → d → ℝ} (hs : GoodRows s) (hE : ∀ j t₁ t₂, t₁ ≠ t₂ →
      InvIndep (W.submatrix id fun _ : Unit => Sum.inr j) (s t₁) (s t₂)) :
    ReadRigid (LinearMap.range (unitPair m)) W s := by
  intro s' W' X hX e
  choose c hc using hX
  obtain rfl : (fun t => unitPair m (c t)) = X := funext hc
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the gate columns
  obtain ⟨l, hl, h⟩ := diagonals_all hd hW hs (s' := s') (Z' := W'.submatrix id Sum.inl)
    fun t => centering_mul_cols (e t) Sum.inl fun i k => by
      rw [Matrix.diagonal_mul (d := s t), mul_unitPair_inl]
      simp [Matrix.diagonal_mul]
  -- the value column of the unit `j`
  have hv : ∀ j, (∀ t t', c t j = c t' j) ∧ ∀ t i, W' i (Sum.inr j)
      = W i (Sum.inr j) * c t j - l i * W i (Sum.inr j) := by
    intro j
    obtain ⟨h1, h2⟩ := values_const (E' := W'.submatrix id fun _ : Unit => Sum.inr j)
      hs.ne_zero hl (hE j) (Z := fun t => Matrix.of fun _ _ => c t j)
      fun t => centering_mul_cols (e t) (fun _ => Sum.inr j) fun i k => by
        rw [Matrix.diagonal_mul (d := s t) (M := W * _), mul_unitPair_inr]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul]
        simp [Matrix.mul_apply]
    refine ⟨fun t t' => congrFun (congrFun (h1 t t') ()) (), fun t i => ?_⟩
    have h3 := congrFun (congrFun (h2 t) i) ()
    rw [Matrix.sub_apply, Matrix.diagonal_mul] at h3
    simpa [Matrix.mul_apply] using h3
  refine ⟨fun t t' => congrArg _ (funext fun j => (hv j).1 t t'), l, hl, fun t => ?_⟩
  ext i k
  rw [Matrix.sub_apply, Matrix.diagonal_mul]
  rcases k with k | k
  · have h1 := congrFun (congrFun h i) k
    rw [Matrix.neg_apply, Matrix.diagonal_mul] at h1
    rw [mul_unitPair_inl, zero_sub]
    exact h1
  · rw [mul_unitPair_inr]
    exact (hv k).2 t i

/-- The columns of the queries and keys of all heads. -/
def queryKey (H n : Type*) : H × (n ⊕ n) → H × (n ⊕ (n ⊕ n)) :=
  fun p => (p.1, Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl k)) p.2)

/-- The columns of the values of head `i`. -/
def valueCols {H n : Type*} (i : H) : n → H × (n ⊕ (n ⊕ n)) :=
  fun k => (i, Sum.inr (Sum.inr k))

/-- **Attention layers with normalized queries and keys:** the columns of the queries and keys do
not move, and give the rescaling; those of the values give one matrix for every head. -/
theorem readRigid_valuePair {H n : Type*} [Fintype H] [DecidableEq H] [Fintype n] [Nontrivial ι]
    (hd : 4 ≤ Fintype.card d) {W : Matrix d (H × (n ⊕ (n ⊕ n))) ℝ}
    (hW : ThreeRows (W.submatrix id (queryKey H n))) {s : ι → d → ℝ} (hs : GoodRows s)
    (hE : ∀ i t₁ t₂, t₁ ≠ t₂ → InvIndep (W.submatrix id (valueCols (n := n) i)) (s t₁) (s t₂)) :
    ReadRigid (LinearMap.range (valuePair H n)) W s := by
  intro s' W' X hX e
  choose Z hZ using hX
  obtain rfl : (fun t => valuePair H n (Z t)) = X := funext hZ
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the columns of the queries and keys
  have h0 : ∀ t a p, (W * (valuePair H n (Z t)).1) a (queryKey H n p) = 0 := by
    rintro t a ⟨i, k | k⟩
    · exact mul_valuePair_query W (Z t) a i k
    · exact mul_valuePair_key W (Z t) a i k
  obtain ⟨l, hl, h⟩ := diagonals_all hd hW hs (s' := s') (Z' := W'.submatrix id (queryKey H n))
    fun t => centering_mul_cols (e t) (queryKey H n) fun a p => by
      rw [Matrix.diagonal_mul (d := s t) (M := W * _), h0]
      simp [Matrix.diagonal_mul]
  -- the columns of the values of head `i`
  have hv : ∀ i, (∀ t t', Z t i = Z t' i) ∧ ∀ t, W'.submatrix id (valueCols (n := n) i)
      = W.submatrix id (valueCols i) * Z t i - diagonal l * W.submatrix id (valueCols i) :=
    fun i => values_const hs.ne_zero hl (hE i) (Z := fun t => Z t i)
      fun t => centering_mul_cols (e t) (valueCols i) fun a k => by
        rw [Matrix.diagonal_mul (d := s t) (M := W * _), valueCols, mul_valuePair_value]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul]
        simp [Matrix.mul_apply, valueCols]
  refine ⟨fun t t' => congrArg _ (funext fun i => (hv i).1 t t'), l, hl, fun t => ?_⟩
  ext a k
  rw [Matrix.sub_apply, Matrix.diagonal_mul]
  have hqk : ∀ p, W' a (queryKey H n p) = (W * (valuePair H n (Z t)).1) a (queryKey H n p)
      - l a * W a (queryKey H n p) := fun p => by
    have h1 := congrFun (congrFun h a) p
    rw [Matrix.neg_apply, Matrix.diagonal_mul] at h1
    rw [h0, zero_sub]
    exact h1
  obtain ⟨i, k | k | k⟩ := k
  · exact hqk (i, Sum.inl k)
  · exact hqk (i, Sum.inr k)
  · have h1 := congrFun (congrFun ((hv i).2 t) a) k
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_apply] at h1
    rw [mul_valuePair_value]
    exact h1

/-! ### The conditions hold at generic points -/

section Generic

variable [Fintype n] [Fintype r] [Fintype ι]

/-- **Generic matrices with at least three columns** have the property that any three rows are
independent. -/
theorem generically_threeRows (hn : 3 ≤ Fintype.card n) :
    Generically fun Z : Matrix d n ℝ => ThreeRows Z := by
  classical
  refine .all fun i => .all fun j => .all fun k => generically_imp fun hij => generically_imp
    fun hik => generically_imp fun hjk => ?_
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hn
  -- a matrix with the rows `e_a`, `e_b`, `e_c`
  refine generically_li (f := fun Z : Matrix d n ℝ => ![Z i, Z j, Z k]) (fun x y => ?_)
    (Matrix.of fun x y => if x = i then (if y = a then 1 else 0)
      else if x = j then (if y = b then 1 else 0) else if y = c then 1 else 0) ?_
  · have h : ∀ i, ContDiff ℝ ⊤ fun Z : Matrix d n ℝ => Z i y := fun i => contDiff_linear
      { toFun := fun Z : Matrix d n ℝ => Z i y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    fin_cases x
    exacts [h i, h j, h k]
  · refine li_three a b c ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hij.symm, hik.symm, hjk.symm, hab, hac, hbc]

/-- **Generic columns `E`, `1/u₁`, `1/u₂`** are independent, if they are at most `d` columns. -/
theorem generically_invIndep (hn : Fintype.card n + 2 ≤ Fintype.card d) :
    Generically fun z : Matrix d n ℝ × (d → ℝ) × (d → ℝ) => InvIndep z.1 z.2.1 z.2.2 := by
  classical
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le (α := n ⊕ Fin 2) (β := d)
    (by rwa [Fintype.card_sum, Fintype.card_fin])
  -- the condition says that a linear map of `(v, a, b)` has the kernel zero
  let F : Matrix d n ℝ × (d → ℝ) × (d → ℝ) → (n → ℝ) × ℝ × ℝ → d → ℝ := fun z x i =>
    (z.1 *ᵥ x.1) i * (z.2.1 i * z.2.2 i) + x.2.1 * z.2.2 i + x.2.2 * z.2.1 i
  have hF : ∀ z, IsLinearMap ℝ (F z) := fun z =>
    { map_add := fun x y => funext fun i => by
        show (z.1 *ᵥ (x.1 + y.1)) i * _ + (x.2.1 + y.2.1) * _ + (x.2.2 + y.2.2) * _
          = ((z.1 *ᵥ x.1) i * _ + _ * _ + _ * _) + ((z.1 *ᵥ y.1) i * _ + _ * _ + _ * _)
        rw [Matrix.mulVec_add, Pi.add_apply]
        ring
      map_smul := fun c x => funext fun i => by
        show (z.1 *ᵥ (c • x.1)) i * _ + (c * x.2.1) * _ + (c * x.2.2) * _
          = c * ((z.1 *ᵥ x.1) i * _ + _ * _ + _ * _)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  -- at columns of the identity, and at scales with one entry zero each, this is so
  refine (generically_ker (L := F) hF (fun x => ?_) (Matrix.of fun i k => if i = ψ (Sum.inl k)
    then 1 else 0, fun i => if i = ψ (Sum.inr 0) then 0 else 1,
    fun i => if i = ψ (Sum.inr 1) then 0 else 1) ?_).mono fun z hz v a b h => ?_
  · have h0 : ∀ i k, ContDiff ℝ ⊤ fun z : Matrix d n ℝ × (d → ℝ) × (d → ℝ) => z.1 i k :=
      fun i k => contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) k
    have h1 : ∀ i, ContDiff ℝ ⊤ fun z : Matrix d n ℝ × (d → ℝ) × (d → ℝ) => z.2.1 i :=
      fun i => contDiff_pi.1 (contDiff_fst.comp contDiff_snd) i
    have h2 : ∀ i, ContDiff ℝ ⊤ fun z : Matrix d n ℝ × (d → ℝ) × (d → ℝ) => z.2.2 i :=
      fun i => contDiff_pi.1 (contDiff_snd.comp contDiff_snd) i
    exact contDiff_pi.2 fun i => (((ContDiff.sum fun k _ => (h0 i k).mul contDiff_const).mul
      ((h1 i).mul (h2 i))).add (contDiff_const.mul (h2 i))).add (contDiff_const.mul (h1 i))
  · rintro ⟨v, a, b⟩ h
    have e1 := congrFun h (ψ (Sum.inr 0))
    have e2 := congrFun h (ψ (Sum.inr 1))
    simp [F, Matrix.mulVec, dotProduct, ψ.injective.eq_iff] at e1 e2
    refine Prod.ext (funext fun k => ?_) (Prod.ext e1 e2)
    have e3 := congrFun h (ψ (Sum.inl k))
    simpa [F, Matrix.mulVec, dotProduct, ψ.injective.eq_iff, e1, e2] using e3
  · have h1 := hz (v, a, b) (funext h)
    exact ⟨congrArg Prod.fst h1, congrArg (fun x => x.2.1) h1, congrArg (fun x => x.2.2) h1⟩

omit [Fintype d] [DecidableEq d] [Fintype r] [Fintype ι] in
/-- Some columns of a matrix can be any matrix. -/
private theorem surjective_cols {κ : Type*} {f : κ → r} (hf : Function.Injective f)
    (E : Matrix d κ ℝ) : ∃ W : Matrix d r ℝ, W.submatrix id f = E :=
  ⟨Matrix.of fun i => Function.extend f (E i) 0, Matrix.ext fun i k => hf.extend_apply (E i) 0 k⟩

omit [DecidableEq d] in
/-- A generic property of some columns of a matrix. -/
private theorem generically_cols {κ : Type*} [Fintype κ] {f : κ → r} (hf : Function.Injective f)
    {P : Matrix d κ ℝ → Prop} (h : Generically P) :
    Generically fun z : Matrix d r ℝ × (ι → d → ℝ) => P (z.1.submatrix id f) :=
  comp_linear h
    { toFun := fun z : Matrix d r ℝ × (ι → d → ℝ) => z.1.submatrix id f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun E => by
      obtain ⟨W, hW⟩ := surjective_cols hf E
      exact ⟨(W, 0), hW⟩

/-- Some columns of a matrix, and the inverse scales of any two timesteps. -/
private theorem generically_cols_invIndep {κ : Type*} [Fintype κ] {f : κ → r}
    (hf : Function.Injective f) (hκ : Fintype.card κ + 2 ≤ Fintype.card d) :
    Generically fun z : Matrix d r ℝ × (ι → d → ℝ) => ∀ t₁ t₂, t₁ ≠ t₂ →
      InvIndep (z.1.submatrix id f) (z.2 t₁) (z.2 t₂) := by
  classical
  refine .all fun t₁ => .all fun t₂ => generically_imp fun ht => ?_
  refine comp_linear (generically_invIndep (n := κ) hκ)
    { toFun := fun z : Matrix d r ℝ × (ι → d → ℝ) => (z.1.submatrix id f, z.2 t₁, z.2 t₂)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun x => ?_
  obtain ⟨W, hW⟩ := surjective_cols hf x.1
  refine ⟨(W, fun t => if t = t₁ then x.2.1 else x.2.2), Prod.ext hW (Prod.ext ?_ ?_)⟩
  · exact ite_eq_left rfl
  · exact ite_eq_right (Ne.symm ht)

/-- Generic reads of layers without symmetries. -/
theorem generically_readRigid_bot [Nontrivial ι] (hd : 4 ≤ Fintype.card d)
    (hr : 3 ≤ Fintype.card r) : Generically fun z : Matrix d r ℝ × (ι → d → ℝ) => GoodRows z.2 →
      ReadRigid (⊥ : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ)) z.1 z.2 :=
  (generically_cols Function.injective_id (generically_threeRows hr)).mono fun _ hz hs =>
    readRigid_bot hd hz hs

/-- Generic reads of layers with gated units. -/
theorem generically_readRigid_unitPair {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial ι]
    (hd : 4 ≤ Fintype.card d) (hm : 3 ≤ Fintype.card m) :
    Generically fun z : Matrix d (m ⊕ m) ℝ × (ι → d → ℝ) => GoodRows z.2 →
      ReadRigid (LinearMap.range (unitPair m)) z.1 z.2 := by
  refine ((generically_cols Sum.inl_injective (generically_threeRows hm)).and
    (Generically.all fun j : m => generically_cols_invIndep (f := fun _ : Unit => Sum.inr j)
      (fun _ _ _ => rfl) ?_)).mono fun z hz hs => readRigid_unitPair hd hz.1 hs hz.2
  rw [Fintype.card_unit]
  omega

/-- Generic reads of attention layers with normalized queries and keys. -/
theorem generically_readRigid_valuePair {H n : Type*} [Fintype H] [DecidableEq H] [Fintype n]
    [Nontrivial ι] (hd : 4 ≤ Fintype.card d) (h1 : Fintype.card n + 2 ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card n) :
    Generically fun z : Matrix d (H × (n ⊕ (n ⊕ n))) ℝ × (ι → d → ℝ) => GoodRows z.2 →
      ReadRigid (LinearMap.range (valuePair H n)) z.1 z.2 := by
  have hq : Function.Injective (queryKey H n) := by
    rintro ⟨i, k | k⟩ ⟨i', k' | k'⟩ h <;> simp_all [queryKey]
  have hv : ∀ i, Function.Injective (valueCols (H := H) (n := n) i) := fun i k k' h => by
    simpa [valueCols] using h
  refine ((generically_cols hq (generically_threeRows ?_)).and
    (Generically.all fun i : H => generically_cols_invIndep (hv i) h1)).mono
      fun z hz hs => readRigid_valuePair hd hz.1 hs hz.2
  rw [Fintype.card_prod, Fintype.card_sum, Nat.mul_add]
  omega

end Generic

end Diffusion
