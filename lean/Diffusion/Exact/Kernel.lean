import Diffusion.Design.Qwen21Reduction
import Diffusion.Exact.First
import Diffusion.Pathway.Theorem

/-!
# Theorem 5: the directions that are flat for free numbers

Paper, Appendix B.5, Step 5: "We have shown that a direction in the kernel of the limit moves the
matrices of the layers by layer symmetries and by rescalings `λ`, `κ`, `λ'`, `κ'` and `λ''`, and
that `ṡ = λ ⊙ s`, `ġ = κ ⊙ g` and the same for `s'`, `g'` and `s''` at all `t ∈ 𝒯`. […] As the
matrices determine the rescalings, these equations hold for all timesteps. […] the equations for `s`
and `s''` show that `λ`, `λ''` and the direction at `A`, `B`, `M_1` and `M_5` are zero. Then `φ̇ =
0`, and those for `g`, `s'` and `g'` show the same for `κ`, `λ'`, `κ'` and the other matrices of the
pathway. This leaves the listed symmetries".

The symmetries are counted with the entries that the reduction fixes (`Design.fixed`): a direction
in the kernel that vanishes at these entries is zero, so the kernel has at most as many dimensions
as there are such entries.

* `eq_zero_of_freeFlat`: such a direction is zero.
* `finrank_le_of_freeFlat`: the dimension of the kernel is at most `redundant`.
-/

namespace Diffusion.Qwen21.Design

open Matrix
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B] {θ η : N.Wts} {Λ : Layout} {K T : Type*} [Nontrivial T]
  {t : K → T → ℝ}

/-! ### The matrices determine the rescalings -/

/-- A row of a matrix that is one of three independent rows is not zero. -/
private theorem exists_entry_ne {d e : ℕ} (hd : 3 ≤ d) {M : Matrix (Fin d) (Fin e) ℝ}
    (h : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![M i, M j, M l]) (i : Fin d) :
    ∃ o, M i o ≠ 0 := by
  -- two more rows
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne i
  obtain ⟨l, hl⟩ : ∃ l : Fin d, l ∉ ({i, j} : Finset (Fin d)) := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_le_card (fun x _ => hall x : (Finset.univ : Finset (Fin d)) ⊆ {i, j})
    have h2 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have h1 := (h i j l hj.symm (Ne.symm hl.1) (Ne.symm hl.2)).ne_zero 0
  by_contra hall
  push Not at hall
  exact h1 (funext hall)

/-- **The rescalings of the first layer and of the readout** are determined by the matrices. -/
private theorem firstMoves_unique (hN : N.InScope) {T : Type*} {t t' : T → ℝ}
    (good : Good θ t) {l κ l₅ l' κ' l₅' : Fin N.d → ℝ} (h : FirstMoves θ η t l κ l₅)
    (h' : FirstMoves θ η t' l' κ' l₅') : l = l' ∧ κ = κ' ∧ l₅ = l₅' := by
  -- `l` from the rows of the query matrices
  have hl : l = l' := by
    funext a
    obtain ⟨i, x, hx⟩ := good.WQ_row a
    have h1 := congrFun (congrFun ((h.WQ i).symm.trans (h'.WQ i)) a) x
    simp only [Matrix.neg_apply, diagonal_mul, neg_inj] at h1
    exact mul_right_cancel₀ hx h1
  subst hl
  -- `l₅` from the rows of the readout
  have hl₅ : l₅ = l₅' := by
    funext a
    obtain ⟨o, ho⟩ := exists_entry_ne (by have := hN.le_d; omega) good.D_rows a
    have h1 := congrFun (congrFun (h.D.symm.trans h'.D) a) o
    simp only [Matrix.neg_apply, diagonal_mul, neg_inj] at h1
    exact mul_right_cancel₀ ho h1
  refine ⟨rfl, ?_, hl₅⟩
  -- the derivative of `C = ∑ W_V W_O` is `-[l] C - C [κ]`
  have hC : ∀ {t : T → ℝ} {κ l₅ : Fin N.d → ℝ}, FirstMoves θ η t l κ l₅ →
      ∑ i, (mWV η 0 i * mWO θ 0 i + mWV θ 0 i * mWO η 0 i)
        = -(diagonal l * ∑ i, mWV θ 0 i * mWO θ 0 i)
          - (∑ i, mWV θ 0 i * mWO θ 0 i) * diagonal κ := by
    intro t κ l₅ h
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨X, h1, h2⟩ := h.WV_WO i
    rw [h1, h2, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  have h1 := (hC h).symm.trans (hC h')
  have h2 : (∑ i, mWV θ 0 i * mWO θ 0 i) * diagonal κ
      = (∑ i, mWV θ 0 i * mWO θ 0 i) * diagonal κ' := sub_right_injective h1
  -- and `C` has a left inverse
  obtain ⟨U, hU, hU'⟩ := good.WV_unit
  obtain ⟨R, hR, hR'⟩ := good.WO_unit
  have h3 : (∑ i, R i * U i) * ∑ i, mWV θ 0 i * mWO θ 0 i = 1 := by
    rw [← hR', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U i), hU, ite_eq_left rfl, Matrix.one_mul]
    · intro i' _ hi'
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U i), hU, ite_eq_right (Ne.symm hi'),
        Matrix.zero_mul, Matrix.mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h4 := congrArg (fun M => (∑ i, R i * U i) * M) h2
  simp only [← Matrix.mul_assoc, h3, Matrix.one_mul] at h4
  exact diagonal_injective h4

/-- **How a direction moves the hidden units of the block `b`,** with rescalings `l` and `κ` of the
scale and the gate and `μ` of the units. -/
private def UnitsMove (θ η : N.Wts) (b : Fin N.B) (l κ : Fin N.d → ℝ) (μ : Fin N.hid → ℝ) : Prop :=
  (∀ i a, mGate η b i a = -(l i * mGate θ b i a))
    ∧ (∀ i a, mValue η b i a = (μ a - l i) * mValue θ b i a)
    ∧ ∀ a i, mOutput η b a i = -((μ a + κ i) * mOutput θ b a i)

/-- **The rescalings of the hidden units** are determined by the matrices. -/
private theorem unitsMove_unique (hN : N.InScope) {T : Type*} {t : T → ℝ} (good : Good θ t)
    {b : Fin N.B} {l κ l' κ' : Fin N.d → ℝ} {μ μ' : Fin N.hid → ℝ} (h : UnitsMove θ η b l κ μ)
    (h' : UnitsMove θ η b l' κ' μ') : l = l' ∧ κ = κ' ∧ μ = μ' := by
  have hd : 3 ≤ N.d := by have := hN.le_d; omega
  -- `l` from the rows of the gate matrix
  have hl : l = l' := by
    funext i
    obtain ⟨a, ha⟩ := exists_entry_ne hd (good.gate_rows b) i
    exact mul_right_cancel₀ ha (neg_injective ((h.1 i a).symm.trans (h'.1 i a)))
  subst hl
  -- `μ` from the first row of the value matrix
  have hμ : μ = μ' := by
    funext a
    have h1 := mul_right_cancel₀ (good.value_top b ⟨0, by omega⟩ a rfl)
      ((h.2.1 ⟨0, by omega⟩ a).symm.trans (h'.2.1 ⟨0, by omega⟩ a))
    exact sub_left_injective h1
  subst hμ
  -- `κ` from the columns of the output matrix
  refine ⟨rfl, funext fun i => ?_, rfl⟩
  obtain ⟨a, ha⟩ := exists_entry_ne hd (M := (mOutput θ b)ᵀ) (good.output_cols b) i
  have h1 := mul_right_cancel₀ (transpose_apply (mOutput θ b) i a ▸ ha)
    (neg_injective ((h.2.2 a i).symm.trans (h'.2.2 a i)))
  exact add_right_injective _ h1

/-! ### Step 5: the pathway -/

omit [NeZero N.B] in
/-- **The scale of the attention layers:** if it moves by a rescaling `l` at the timesteps `T₀`,
the pathway and its matrix `M_1` do not move, and `l = 0`. -/
private theorem eq_zero_of_scale (hN : N.InScope) {T₀ : Set ℝ} {l : Fin N.d → ℝ}
    (hM : LinearIndependent ℝ fun i => mM θ 0 i)
    (hpath : PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
      (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)))
    (h : ∀ τ ∈ T₀, modDir θ η 0 τ = l * scale θ 0 τ) :
    mA η = 0 ∧ mB η = 0 ∧ mM η 0 = 0 ∧ l = 0 := by
  have : Nonempty (Fin N.d) := ⟨⟨0, by have := hN.le_d; omega⟩⟩
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_relation hpath hM (η := (mA η, mB η))
    (N := fun i => l * mM θ 0 i - mM η 0 i) (n := l) fun τ hτ => by
      have h1 := h τ hτ
      funext a
      have h2 := congrFun h1 a
      simp only [modDir, φDir, scale, mod, Pi.add_apply, Pi.mul_apply, Matrix.vecMul,
        dotProduct] at h2
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have h3 : ∑ i, pathway N.ω (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) τ i
          * (l a * mM θ 0 i a) = l a * ∑ i, φ θ τ i * mM θ 0 i a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [h3]
      change _ + ∑ i, pathway N.ω (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) τ i
          * mM η 0 i a = l a * (1 + ∑ i, φ θ τ i * mM θ 0 i a) at h2
      linear_combination h2
  refine ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, ?_, h3⟩
  funext i
  have h4 := congrFun h2 i
  simp only [h3, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h4
  exact h4

omit [NeZero N.B] in
/-- If `A` and `B` do not move, the pathway does not move. -/
private theorem modDir_eq (hA : mA η = 0) (hB : mB η = 0) (k : Fin 5) (τ : ℝ) :
    modDir θ η k τ = φ θ τ ᵥ* mM η k := by
  have h1 : φDir θ η τ = 0 := by
    rw [φDir, hA, hB]
    exact (congrArg (fun q => pathwayDir N.ω _ q τ) (map_zero _)).trans (pathwayDir_zero _ _ _)
  rw [modDir, h1, Matrix.zero_vecMul, zero_add]

omit [NeZero N.B] in
/-- **The other scales:** if `φ Ṁ = l ⊙ (1 + φ M)` at the timesteps `T₀`, then `Ṁ = 0` and
`l = 0`. -/
private theorem eq_zero_of_scale' (hN : N.InScope) {T₀ : Set ℝ} {l : Fin N.d → ℝ}
    (hpath : PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
      (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ))) (k : Fin 5)
    (h : ∀ τ ∈ T₀, φ θ τ ᵥ* mM η k = l * scale θ k τ) : mM η k = 0 ∧ l = 0 := by
  have : Nonempty (Fin N.d) := ⟨⟨0, by have := hN.le_d; omega⟩⟩
  -- one column after the other
  have h1 : ∀ a, (fun i => mM η k i a - l a * mM θ k i a) = 0 ∧ -l a = 0 := fun a =>
    hpath.eq_zero fun τ hτ => by
      have h2 := congrFun (h τ hτ) a
      simp only [scale, mod, Pi.mul_apply, Matrix.vecMul, dotProduct] at h2
      change ∑ i, φ θ τ i * (mM η k i a - l a * mM θ k i a) + -l a = 0
      have h3 : ∑ i, φ θ τ i * (l a * mM θ k i a) = l a * ∑ i, φ θ τ i * mM θ k i a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h3]
      change _ = l a * (1 + ∑ i, φ θ τ i * mM θ k i a) at h2
      linear_combination h2
  have hl : l = 0 := funext fun a => neg_eq_zero.1 (h1 a).2
  refine ⟨?_, hl⟩
  ext i a
  have h2 := congrFun (h1 a).1 i
  simpa [hl] using h2

/-- For a gate `g = tanh y`, `ġ = κ g` says that `ẏ = ½ κ sinh(2 y)`. -/
private theorem eq_sinh_of_tanh {y y' l : ℝ}
    (h : (1 - Real.tanh y ^ 2) * y' = l * Real.tanh y) : y' = l / 2 * Real.sinh (2 * y) := by
  have hc := (Real.cosh_pos y).ne'
  have h1 := Real.cosh_sq y
  rw [Real.tanh_eq_sinh_div_cosh] at h
  field_simp at h
  rw [h1, add_sub_cancel_left, one_mul] at h
  rw [Real.sinh_two_mul, h]
  ring

omit [NeZero N.B] in
/-- **The gates:** if `(1 - g²) ⊙ φ Ṁ = κ ⊙ g` for `g = tanh(φ M)` at the timesteps `T₁`, then
`Ṁ = 0` and `κ = 0`. -/
private theorem eq_zero_of_gates {T₁ : Set ℝ} {κ : Fin N.d → ℝ} (k : Fin 5)
    (hsinh : ∀ i, SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ))
      ((mM θ k)ᵀ i))
    (h : ∀ τ ∈ T₁, ∀ i, (1 - Real.tanh (mod θ k τ i) ^ 2) * (φ θ τ ᵥ* mM η k) i
      = κ i * gates θ k τ i) : mM η k = 0 ∧ κ = 0 := by
  have h1 : ∀ i, (mM η k)ᵀ i = 0 ∧ κ i / 2 = 0 := fun i =>
    hsinh i _ _ fun τ hτ => eq_sinh_of_tanh (h τ hτ i)
  refine ⟨?_, funext fun i => ?_⟩
  · ext a i
    exact congrFun (h1 i).1 a
  · have h2 := (h1 i).2
    show κ i = 0
    linarith

/-! ### The entries that the reduction fixes -/

/-- The centered row, entry by entry. -/
private theorem vecMul_centering {d : Type*} [Fintype d] [DecidableEq d] (x : d → ℝ) (j : d) :
    (x ᵥ* centering d) j = x j - (∑ i, x i) / (Fintype.card d : ℝ) := by
  rw [centering, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_one,
    smul_eq_mul]
  rw [div_eq_inv_mul]

omit [NeZero N.B] in
/-- A matrix whose rows have equal entries, and whose last column is zero, is zero. -/
private theorem eq_zero_of_centering {e : ℕ} (hd : 0 < N.d) {M : Matrix (Fin e) (Fin N.d) ℝ}
    (h : M * centering (Fin N.d) = 0) (h0 : ∀ i (j : Fin N.d), (j : ℕ) + 1 = N.d → M i j = 0) :
    M = 0 := by
  have : Nonempty (Fin N.d) := ⟨⟨0, hd⟩⟩
  -- the entry minus the mean of its row is zero
  have h1 : ∀ i j, M i j = (∑ j', M i j') / Fintype.card (Fin N.d) := by
    intro i j
    have h2 := vecMul_centering (M i) j
    have h3 : (M i ᵥ* centering (Fin N.d)) j = 0 := congrFun (congrFun h i) j
    rw [h3] at h2
    linarith
  ext i j
  rw [h1 i j, ← h1 i ⟨N.d - 1, by omega⟩, h0 i _ (by simp only; omega)]
  rfl

/-- **The heads of one block:** if a direction moves them by symmetries only, and the fixed entries
of `W_V` do not move, the value and output matrices do not move. -/
private theorem heads_eq_zero {T : Type*} {t : T → ℝ} (good : Good θ t)
    (hfix : ∀ e, (fixed e).isSome → η e = 0) {b : Fin N.B} {i : Fin N.H}
    (h : ∃ X : Matrix N.Head N.Head ℝ, mWV η b i = mWV θ b i * X ∧ mWO η b i = -(X * mWO θ b i)) :
    mWV η b i = 0 ∧ mWO η b i = 0 := by
  obtain ⟨X, h1, h2⟩ := h
  have hX : X = 0 := good.WV_top b i X fun a x ha => by
    rw [← h1]
    exact hfix (.WV b i a x) (by simp [fixed, ha])
  rw [hX, Matrix.mul_zero] at h1
  rw [hX, Matrix.zero_mul, neg_zero] at h2
  exact ⟨h1, h2⟩

/-- **The gains of one block** do not move, if the fixed entries do not move. -/
private theorem gains_eq_zero {T : Type*} {t : T → ℝ} (good : Good θ t)
    (hfix : ∀ e, (fixed e).isSome → η e = 0) {b : Fin N.B} (h : GainsMove θ η b)
    (x : Fin N.p × Fin 2) : η (.gQ b x) = 0 ∧ η (.gK b x) = 0 := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨j, c⟩ := x
  have h1 := (hα j 0).2
  rw [hfix (.gQ b (j, 0)) (by simp [fixed]), eq_comm, neg_eq_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_right (good.gQ_ne b (j, 0))
  rw [(hα j c).1, (hα j c).2, h2]
  simp

/-! ### The two theorems -/

/-- **A direction that is flat for free numbers and vanishes at the entries that the reduction fixes
is zero.** The timesteps come in families `t k`, `k ∈ K`, and the weights are good for each of them;
together they contain the timesteps `T₀` and `T₁` of Lemma 9, for which the pathway of `θ` is rigid.
-/
theorem eq_zero_of_freeFlat (hN : N.InScope) (R : Rich Λ) (good : ∀ k, Good θ (t k))
    {T₀ T₁ : Set ℝ}
    (hT₀ : ∀ τ ∈ T₀, ∃ k j, t k j = τ) (hT₁ : ∀ τ ∈ T₁, ∃ k j, t k j = τ) [Nonempty K]
    (hM : LinearIndependent ℝ fun i => mM θ 0 i)
    (hpath : PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
      (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)))
    (h₁ : ∀ i, SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ 1)ᵀ i))
    (h₃ : ∀ i, SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ 3)ᵀ i))
    (h : ∀ k j, FreeFlat θ η Λ (t k j)) (hfix : ∀ e, (fixed e).isSome → η e = 0) : η = 0 := by
  have hd : 0 < N.d := by have := hN.le_d; omega
  -- the rescalings of the first layer and the readout, for every family of timesteps
  have hF : ∀ k, ∃ l κ l₅ : Fin N.d → ℝ, FirstMoves θ η (t k) l κ l₅ := fun k =>
    first_rigid hN R (good k) fun j => firstFlat hN R (good k) (h k) j
  choose l κ l₅ hF using hF
  -- the rescalings of the hidden units
  have hU : ∀ k, ∃ l κ : Fin N.d → ℝ, (∀ j, φ θ (t k j) ᵥ* mM η 2 = l * scale θ 2 (t k j))
      ∧ (∀ j i, (1 - Real.tanh (mod θ 3 (t k j) i) ^ 2) * (φ θ (t k j) ᵥ* mM η 3) i
        = κ i * gates θ 3 (t k j) i) ∧ ∀ b, ∃ μ, UnitsMove θ η b l κ μ := fun k =>
    later_units hN R (good k) (h k)
  choose l' κ' hs' hg' hU using hU
  choose μ hU using hU
  -- the matrices determine them, so they are the same for all families
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hF' : ∀ k, FirstMoves θ η (t k) (l k₀) (κ k₀) (l₅ k₀) := fun k => by
    obtain ⟨h1, h2, h3⟩ := firstMoves_unique hN (good k₀) (hF k₀) (hF k)
    rw [h1, h2, h3]
    exact hF k
  have hl' : ∀ k, l' k = l' k₀ ∧ κ' k = κ' k₀ := fun k => by
    obtain ⟨h1, h2, -⟩ := unitsMove_unique hN (good k₀) (hU k 0) (hU k₀ 0)
    exact ⟨h1, h2⟩
  -- the scale of the attention layers: `A`, `B` and `M_1` do not move
  obtain ⟨hA, hB, hM0, hl⟩ := eq_zero_of_scale hN hM hpath (η := η) (l := l k₀) fun τ hτ => by
    obtain ⟨k, j, rfl⟩ := hT₀ τ hτ
    exact (hF' k).scale j
  -- the scales of the readout and of the SwiGLU layers
  obtain ⟨hM4, hl₅⟩ := eq_zero_of_scale' hN hpath (η := η) (l := l₅ k₀) 4 fun τ hτ => by
    obtain ⟨k, j, rfl⟩ := hT₀ τ hτ
    rw [← modDir_eq hA hB]
    exact (hF' k).readout j
  obtain ⟨hM2, hl2⟩ := eq_zero_of_scale' hN hpath (η := η) (l := l' k₀) 2 fun τ hτ => by
    obtain ⟨k, j, rfl⟩ := hT₀ τ hτ
    rw [← (hl' k).1]
    exact hs' k j
  -- the gates
  obtain ⟨hM1, hκ⟩ := eq_zero_of_gates (η := η) (κ := κ k₀) 1 h₁ fun τ hτ i => by
    obtain ⟨k, j, rfl⟩ := hT₁ τ hτ
    rw [← modDir_eq hA hB]
    exact congrFun ((hF' k).gate j) i
  obtain ⟨hM3, hκ'⟩ := eq_zero_of_gates (η := η) (κ := κ' k₀) 3 h₃ fun τ hτ i => by
    obtain ⟨k, j, rfl⟩ := hT₁ τ hτ
    rw [← (hl' k).2]
    exact hg' k j i
  have hF₀ := hF k₀
  rw [hl, hκ, hl₅] at hF₀
  have hU₀ := hU k₀
  rw [hl2, hκ'] at hU₀
  -- the heads of all blocks
  have hheads : ∀ b, (∀ i, mWQ η b i = 0 ∧ mWK η b i = 0 ∧ mWV η b i = 0 ∧ mWO η b i = 0)
      ∧ GainsMove θ η b := by
    intro b
    by_cases hb : b = 0
    · subst hb
      refine ⟨fun i => ⟨?_, ?_, heads_eq_zero (good k₀) hfix ?_⟩, hF₀.gains⟩
      · rw [hF₀.WQ i, diagonal_zero', Matrix.zero_mul, neg_zero]
      · rw [hF₀.WK i, diagonal_zero', Matrix.zero_mul, neg_zero]
      · obtain ⟨X, h1, h2⟩ := hF₀.WV_WO i
        rw [diagonal_zero', Matrix.zero_mul, sub_zero] at h1
        rw [diagonal_zero', Matrix.mul_zero, sub_zero] at h2
        exact ⟨X, h1, h2⟩
    · obtain ⟨h1, h2⟩ := later_heads hN R (good k₀) (h k₀) b hb
      exact ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, heads_eq_zero (good k₀) hfix (h1 i).2.2⟩, h2⟩
  -- the rescalings of the hidden units vanish
  have hμ : ∀ b a, μ k₀ b a = 0 := by
    intro b a
    have h1 := (hU₀ b).2.1 ⟨0, hd⟩ a
    have h2 : mValue η b ⟨0, hd⟩ a = 0 := hfix (.value b ⟨0, hd⟩ a) (by simp [fixed])
    rw [h2, eq_comm, Pi.zero_apply, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right ((good k₀).value_top b ⟨0, hd⟩ a rfl)
  -- the embeddings
  have hgain : ∀ a, η (.gain a) = 0 := fun a => hfix _ (by simp [fixed])
  have hT₂ : mT₂ η = 0 := eq_zero_of_centering hd hF₀.T₂ fun i j hj =>
    hfix (.T₂ i j) (by simp [fixed, hj])
  have hE : mE η = 0 := eq_zero_of_centering hd hF₀.E fun i j hj =>
    hfix (.E i j) (by simp [fixed, hj])
  funext e
  cases e with
  | gain a => exact hgain a
  | T₁ a j =>
    have h1 := congrFun (congrFun hF₀.T₁ a) j
    simp only [Matrix.add_apply, diagonal_mul, hgain, zero_mul, zero_add, Matrix.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left ((good k₀).gain_ne a)
  | T₂ i j => exact congrFun (congrFun hT₂ i) j
  | E i j => exact congrFun (congrFun hE i) j
  | WQ b i a x => exact congrFun (congrFun ((hheads b).1 i).1 a) x
  | WK b i a x => exact congrFun (congrFun ((hheads b).1 i).2.1 a) x
  | WV b i a x => exact congrFun (congrFun ((hheads b).1 i).2.2.1 a) x
  | WO b i x a => exact congrFun (congrFun ((hheads b).1 i).2.2.2 x) a
  | gQ b x => exact (gains_eq_zero (good k₀) hfix (hheads b).2 x).1
  | gK b x => exact (gains_eq_zero (good k₀) hfix (hheads b).2 x).2
  | gate b a j =>
    refine ((hU₀ b).1 a j).trans ?_
    rw [Pi.zero_apply, zero_mul, neg_zero, Pi.zero_apply]
  | value b a j =>
    refine ((hU₀ b).2.1 a j).trans ?_
    rw [hμ, Pi.zero_apply, sub_zero, zero_mul, Pi.zero_apply]
  | output b j a =>
    refine ((hU₀ b).2.2 j a).trans ?_
    rw [hμ, Pi.zero_apply, add_zero, zero_mul, neg_zero, Pi.zero_apply]
  | A r j => exact congrFun (congrFun hA r) j
  | B i j => exact congrFun (congrFun hB i) j
  | M k i j =>
    have h1 : mM η k = 0 := by
      fin_cases k
      · exact hM0
      · exact hM1
      · exact hM2
      · exact hM3
      · exact hM4
    exact congrFun (congrFun h1 i) j
  | D a o =>
    have h1 : mD η = 0 := by rw [hF₀.D, diagonal_zero', Matrix.zero_mul, neg_zero]
    exact congrFun (congrFun h1 a) o

/-- **The kernel has at most as many dimensions as there are redundant parameters.** -/
theorem finrank_le_of_freeFlat (hN : N.InScope) (R : Rich Λ) (good : ∀ k, Good θ (t k))
    {T₀ T₁ : Set ℝ}
    (hT₀ : ∀ τ ∈ T₀, ∃ k j, t k j = τ) (hT₁ : ∀ τ ∈ T₁, ∃ k j, t k j = τ) [Nonempty K]
    (hM : LinearIndependent ℝ fun i => mM θ 0 i)
    (hpath : PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
      (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)))
    (h₁ : ∀ i, SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ 1)ᵀ i))
    (h₃ : ∀ i, SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ 3)ᵀ i))
    (V : Submodule ℝ N.Wts) (hV : ∀ η ∈ V, ∀ k j, FreeFlat θ η Λ (t k j)) :
    Module.finrank ℝ V ≤ N.redundant := by
  classical
  -- the entries that the reduction fixes, as a linear map on `V`
  let f : V →ₗ[ℝ] ({e : N.Entry // (fixed e).isSome} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).comp V.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro η hη
    exact Subtype.ext (eq_zero_of_freeFlat hN R good hT₀ hT₁ hM hpath h₁ h₃ (hV η η.2)
      fun e he => congrFun hη ⟨e, he⟩)
  -- so the dimension of `V` is at most their number
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have hH : 0 < N.H := by have := hN.two_le_H; omega
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, card_fixed hH hN.p_pos] at h1

end Diffusion.Qwen21.Design
