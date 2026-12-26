import Diffusion.Exact.Good
import Diffusion.Pathway.Theorem

/-!
# Theorem 5: tools for generic conditions, and the conditions on single matrices

"This is so if it is so at one choice of them": every condition of `GoodAt` says that some linear
map has the kernel zero, that some rows are independent, or that some number is not zero. It holds
at generic points if it holds at one point, the *witness*.

* `generically_ker`, `generically_matrix`, `generically_li`: the tools, for linear maps, matrices
  and rows. `exists_left_inverse`, `exists_blocks`: inverses from a kernel that is zero.
* `Point`: weights and free modulations.
* `slot`, `block`: the coordinates of all heads together are the coordinates of a hidden state, and
  the matrices that copy the coordinates of one head.
* `mod_ne`, `cross`, `WV_unit`, …: the conditions of `GoodAt` that concern single matrices and
  modulations, with the names of the fields.
-/

namespace Diffusion.Qwen21.Design.GenericFields

open Matrix
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

/-! ### Tools -/

section Tools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A property under a condition that does not depend on the point. -/
theorem generically_imp {q : Prop} {P : E → Prop} (h : q → Generically P) :
    Generically fun x => q → P x := by
  by_cases hq : q
  · exact (h hq).mono fun x hx _ => hx
  · exact .of_forall fun x hx => absurd hx hq

/-- The entries of a diagonal matrix are smooth. -/
@[fun_prop]
theorem contDiff_diagonal_of {ι : Type*} [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞}
    {f : E → ι → ℝ} (hf : ContDiff ℝ n f) (i j : ι) :
    ContDiff ℝ n fun x => diagonal (f x) i j := by
  by_cases h : i = j
  · subst h
    simpa using contDiff_pi.1 hf i
  · simp only [diagonal_apply_ne _ h]
    exact contDiff_const

/-- **Trivial kernel at one point, trivial kernel at generic points,** for linear maps `L x` that
are smooth in `x`. -/
theorem generically_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : E → V → W}
    (hl : ∀ x, IsLinearMap ℝ (L x)) (hL : ∀ v, ContDiff ℝ ⊤ fun x => L x v) (x₀ : E)
    (h : ∀ v, L x₀ v = 0 → v = 0) : Generically fun x => ∀ v, L x v = 0 → v = 0 := by
  refine (generically_injective (fun x => (hl x).mk' (L x)) hL (x₀ := x₀) ?_).mono fun x hx _ hv =>
    hx (hv.trans (hl x).map_zero.symm)
  exact (injective_iff_map_eq_zero _).2 h

/-- The same for the maps `v ↦ A v` of matrices. -/
theorem generically_matrix {κ ι : Type*} [Fintype κ] [Fintype ι] {A : E → Matrix κ ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ⊤ fun x => A x i j) (x₀ : E) (h : ∀ v, A x₀ *ᵥ v = 0 → v = 0) :
    Generically fun x => ∀ v, A x *ᵥ v = 0 → v = 0 :=
  generically_ker (L := fun x v => A x *ᵥ v) (fun x => (A x).mulVecLin.isLinear)
    (fun _ => contDiff_pi.2 fun i => ContDiff.sum fun j _ => (hA i j).mul contDiff_const) x₀ h

/-- **Independent at one point, independent at generic points.** -/
theorem generically_li {n : ℕ} {κ : Type*} [Fintype κ] {f : E → Fin n → κ → ℝ}
    (hf : ∀ k i, ContDiff ℝ ⊤ fun x => f x k i) (x₀ : E) (h : LinearIndependent ℝ (f x₀)) :
    Generically fun x => LinearIndependent ℝ (f x) := by
  refine (generically_injective (fun x => Fintype.linearCombination ℝ (f x)) (fun c => ?_)
    (x₀ := x₀) (linearIndependent_iff_injective_fintypeLinearCombination.1 h)).mono fun x hx =>
      linearIndependent_iff_injective_fintypeLinearCombination.2 hx
  show ContDiff ℝ ⊤ fun x => ∑ k, c k • f x k
  exact ContDiff.sum fun k _ => contDiff_pi.2 fun i => contDiff_const.mul (hf k i)

/-- Two vectors with a minor that is not zero are independent. -/
theorem li_two {κ : Type*} {u v : κ → ℝ} (i j : κ) (h : u i * v j ≠ u j * v i) :
    LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun s t he => ?_
  have h1 : s * u i + t * v i = 0 := congrFun he i
  have h2 : s * u j + t * v j = 0 := congrFun he j
  have h3 : u i * v j - u j * v i ≠ 0 := sub_ne_zero.2 h
  exact ⟨(mul_eq_zero.1 (show s * (u i * v j - u j * v i) = 0 by
      linear_combination v j * h1 - v i * h2)).resolve_right h3,
    (mul_eq_zero.1 (show t * (u i * v j - u j * v i) = 0 by
      linear_combination u i * h2 - u j * h1)).resolve_right h3⟩

/-- Three vectors with a triangular minor are independent. -/
theorem li_three {κ : Type*} {u v w : κ → ℝ} (i j l : κ) (hui : u i = 1) (hvi : v i = 0)
    (hwi : w i = 0) (hvj : v j = 1) (hwj : w j = 0) (hwl : w l = 1) :
    LinearIndependent ℝ ![u, v, w] := by
  refine Fintype.linearIndependent_iff.2 fun g he => ?_
  rw [Fin.sum_univ_three] at he
  have h0 : g 0 * u i + g 1 * v i + g 2 * w i = 0 := congrFun he i
  have h1 : g 0 * u j + g 1 * v j + g 2 * w j = 0 := congrFun he j
  have h2 : g 0 * u l + g 1 * v l + g 2 * w l = 0 := congrFun he l
  rw [hui, hvi, hwi] at h0
  have g0 : g 0 = 0 := by linarith
  rw [hvj, hwj, g0] at h1
  have g1 : g 1 = 0 := by linarith
  rw [hwl, g0, g1] at h2
  have g2 : g 2 = 0 := by linarith
  intro k
  fin_cases k
  exacts [g0, g1, g2]

/-- A matrix with the kernel zero has a left inverse. -/
theorem exists_left_inverse {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι ℝ} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ B : Matrix ι κ ℝ, B * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin'] at h1

/-- **Matrices that are invertible together:** if the matrices `W i` together are a square matrix
with the kernel zero, then the blocks `U i` of its inverse are inverses. -/
theorem exists_blocks {H : ℕ} {δ h : Type*} [Fintype δ] [Fintype h] [DecidableEq δ] [DecidableEq h]
    (e : Fin H × h ≃ δ) {W : Fin H → Matrix δ h ℝ}
    (hW : ∀ v : Fin H × h → ℝ, (Matrix.of fun a (y : Fin H × h) => W y.1 a y.2) *ᵥ v = 0 → v = 0) :
    ∃ U : Fin H → Matrix h δ ℝ,
      (∀ i i', U i * W i' = if i = i' then 1 else 0) ∧ ∑ i, W i * U i = 1 := by
  obtain ⟨B, hB⟩ := exists_left_inverse hW
  refine ⟨fun i => Matrix.of fun x a => B (i, x) a, fun i i' => ?_, ?_⟩
  · ext x y
    have h1 := congrFun (congrFun hB (i, x)) (i', y)
    have h2 : ∑ a, B (i, x) a * W i' a y
        = (1 : Matrix (Fin H × h) (Fin H × h) ℝ) (i, x) (i', y) := h1
    rw [Matrix.mul_apply]
    refine h2.trans ?_
    by_cases hi : i = i'
    · subst hi
      simp [Matrix.one_apply]
    · simp [hi]
  · have h3 := (Matrix.mul_eq_one_comm_of_equiv e).1 hB
    rw [← h3]
    ext a a'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl

end Tools

/-! ### The matrix `P` -/

section Centering

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- `v P` is `v` without its mean. -/
theorem vecMul_centering (v : δ → ℝ) (i : δ) :
    (v ᵥ* centering δ) i = v i - (Fintype.card δ : ℝ)⁻¹ * ∑ a, v a := by
  simp only [centering, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp [Matrix.vecMul, dotProduct]

/-- `P v` is `v` without its mean. -/
theorem centering_mulVec (v : δ → ℝ) (i : δ) :
    (centering δ *ᵥ v) i = v i - (Fintype.card δ : ℝ)⁻¹ * ∑ a, v a := by
  simp only [centering, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct]

/-- A row with the sum zero stays the same. -/
theorem vecMul_centering_eq {v : δ → ℝ} (h : ∑ a, v a = 0) : v ᵥ* centering δ = v := by
  funext i
  rw [vecMul_centering, h, mul_zero, sub_zero]

/-- A column with the sum zero stays the same. -/
theorem centering_mulVec_eq {v : δ → ℝ} (h : ∑ a, v a = 0) : centering δ *ᵥ v = v := by
  funext i
  rw [centering_mulVec, h, mul_zero, sub_zero]

/-- The row `v P` has the sum zero. -/
theorem sum_vecMul_centering [Nonempty δ] (v : δ → ℝ) : ∑ i, (v ᵥ* centering δ) i = 0 := by
  have h0 : (Fintype.card δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [vecMul_centering, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- If `P v = 0`, then all entries of `v` are equal. -/
theorem eq_of_centering_mulVec {v : δ → ℝ} (h : centering δ *ᵥ v = 0) (i j : δ) : v i = v j := by
  have h1 := congrFun h i
  have h2 := congrFun h j
  rw [centering_mulVec] at h1 h2
  simp only [Pi.zero_apply] at h1 h2
  linarith

/-- The row `e_a - e_b`. -/
def diff (a b : δ) : δ → ℝ := fun i => (if i = a then 1 else 0) - if i = b then 1 else 0

/-- It has the sum zero. -/
theorem sum_diff (a b : δ) : ∑ i, diff a b i = 0 := by
  simp [diff, Finset.sum_sub_distrib]

end Centering

/-! ### The coordinates of the heads -/

section Slots

/-- The points: the weights and the free modulations. -/
abbrev Point (N : Design) (T : Type*) : Type _ := N.Wts × (Fin 5 → Option T → Fin N.d → ℝ)

/-- **The coordinates of all heads together are the coordinates of a hidden state,** `d = H d_h`. -/
noncomputable def slot (N : Design) : Fin N.H × N.Head ≃ Fin N.d :=
  Fintype.equivOfCardEq (by
    show Fintype.card (Fin N.H × Fin N.p × Fin 2) = Fintype.card (Fin (N.H * (2 * N.p)))
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring)

/-- The matrix that copies the coordinates of the head `i`. -/
noncomputable def block (N : Design) (i : Fin N.H) : Matrix (Fin N.d) N.Head ℝ :=
  Matrix.of fun a x => if a = slot N (i, x) then 1 else 0

variable {N : Design}

/-- Different coordinates of the heads are different coordinates of a hidden state. -/
theorem slot_eq {i i' : Fin N.H} {x x' : N.Head} :
    slot N (i, x) = slot N (i', x') ↔ i = i' ∧ x = x' := by
  rw [(slot N).injective.eq_iff, Prod.mk.injEq]

/-- A matrix `block i` times a column. -/
theorem block_mulVec (i i' : Fin N.H) (v : N.Head → ℝ) (x : N.Head) :
    (block N i *ᵥ v) (slot N (i', x)) = if i' = i then v x else 0 := by
  by_cases h : i' = i
  · subst h
    simp [Matrix.mulVec, dotProduct, block]
  · simp [Matrix.mulVec, dotProduct, block, h]

/-- A row times a matrix `block i`. -/
theorem vecMul_block (i : Fin N.H) (v : Fin N.d → ℝ) (x : N.Head) :
    (v ᵥ* block N i) x = v (slot N (i, x)) := by
  simp [Matrix.vecMul, dotProduct, block]

/-- A row times the transposed matrix. -/
theorem vecMul_block_transpose (i i' : Fin N.H) (v : N.Head → ℝ) (x : N.Head) :
    (v ᵥ* (block N i)ᵀ) (slot N (i', x)) = if i' = i then v x else 0 := by
  rw [Matrix.vecMul_transpose, block_mulVec]

/-- All heads together copy everything. -/
theorem sum_block : ∑ i, block N i * (block N i)ᵀ = 1 := by
  refine Matrix.ext_of_mulVec_single fun a => ?_
  funext b
  obtain ⟨⟨i, x⟩, rfl⟩ := (slot N).surjective b
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  simp only [← Matrix.mulVec_mulVec, block_mulVec, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.mulVec_transpose, vecMul_block, Matrix.one_mulVec]

/-- There is another head. -/
theorem exists_other (hH : 2 ≤ N.H) (i : Fin N.H) : ∃ i', i ≠ i' := by
  have : Nontrivial (Fin N.H) := Fin.nontrivial_iff_two_le.2 hH
  exact (exists_ne i).imp fun _ h => h.symm

/-- There is a third coordinate. -/
theorem exists_third (hd : 3 ≤ N.d) (i j : Fin N.d) : ∃ l, l ≠ i ∧ l ≠ j := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i, j}) (t := (Finset.univ : Finset (Fin N.d))) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega))
  exact ⟨l, by simpa [not_or] using hl⟩

/-- **The scales of the witnesses:** for every coordinate `i` the coordinates go to different
timesteps, and `i` goes to the timestep `0`. -/
theorem exists_place {T : Type*} [Fintype T] [DecidableEq T] (hT : N.d ≤ Fintype.card T + 1)
    (i : Fin N.d) : ∃ ψ : Fin N.d → Option T, Function.Injective ψ ∧ ψ i = none := by
  obtain ⟨φ⟩ : Nonempty (Fin N.d ↪ Option T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT)
  exact ⟨fun a => Equiv.swap (φ i) none (φ a),
    (Equiv.swap (φ i) none).injective.comp φ.injective, Equiv.swap_apply_left _ _⟩

end Slots

/-! ### Single entries -/

section Entries

variable {N : Design} {T : Type*} [Fintype T]

/-- One weight is not zero. -/
theorem weight_ne (e : N.Entry) : Generically fun p : Point N T => p.1 e ≠ 0 :=
  generically_ne_zero (G := fun p : Point N T => p.1 e) (by fun_prop) (x₀ := (fun _ => 1, 0))
    one_ne_zero

/-- `mod_ne`: no entry of a modulation is zero. -/
theorem mod_ne : Generically fun p : Point N T => ∀ k j i, p.2 k j i ≠ 0 :=
  .all fun k => .all fun j => .all fun i =>
    generically_ne_zero (G := fun p : Point N T => p.2 k j i) (by fun_prop)
      (x₀ := (0, fun _ _ _ => 1)) one_ne_zero

/-- `gK_sq`: the squares of the two gains of a rotation plane are different. -/
theorem gK_sq : Generically fun p : Point N T => ∀ b j,
    p.1 (.gK b (j, 0)) ^ 2 ≠ p.1 (.gK b (j, 1)) ^ 2 :=
  .all fun b => .all fun j =>
    (generically_ne_zero (G := fun p : Point N T => p.1 (.gK b (j, 0)) ^ 2
      - p.1 (.gK b (j, 1)) ^ 2) (by fun_prop)
      (x₀ := (fun e => match e with
        | .gK _ x => if x.2 = 0 then 1 else 0
        | _ => 0, 0)) (by simp)).mono fun _ h => sub_ne_zero.1 h

/-- The modulations at two timesteps have no equal ratios: the condition `ratio`, without
fractions. -/
theorem cross [DecidableEq T] : Generically fun p : Point N T => ∀ k (j₁ j₂ : Option T), j₁ ≠ j₂ →
    ∀ i i', i ≠ i' → p.2 k j₂ i * p.2 k j₁ i' ≠ p.2 k j₂ i' * p.2 k j₁ i :=
  .all fun k => .all fun j₁ => .all fun j₂ => generically_imp fun hj => .all fun i => .all fun i' =>
    generically_imp fun hi =>
    (generically_ne_zero (G := fun p : Point N T => p.2 k j₂ i * p.2 k j₁ i'
      - p.2 k j₂ i' * p.2 k j₁ i) (by fun_prop)
      (x₀ := (0, fun _ j a => if (j = j₂ ↔ a = i) then 1 else 0)) (by
        simp [hj, hi.symm])).mono fun _ h => sub_ne_zero.1 h

/-- Rows `1/u` and `1/v` are independent, if `u` and `v` have no equal ratios. -/
theorem li_inv {κ : Type*} {u v : κ → ℝ} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (i i' : κ)
    (h : v i * u i' ≠ v i' * u i) : LinearIndependent ℝ ![u⁻¹, v⁻¹] := by
  refine li_two i i' fun he => h ?_
  simp only [Pi.inv_apply] at he
  have h1 := hu i
  have h2 := hu i'
  have h3 := hv i
  have h4 := hv i'
  field_simp at he
  linear_combination he

end Entries

/-! ### Conditions on single matrices -/

section Matrices

variable {N : Design} {T : Type*} [Fintype T]

/-- **A witness:** all matrices of a head copy its coordinates. -/
noncomputable def copies (N : Design) : N.Wts := fun e => match e with
  | .WQ _ i a x => block N i a x
  | .WK _ i a x => block N i a x
  | .WV _ i a x => block N i a x
  | .WO _ i x a => block N i a x
  | _ => 0

/-- `WV_unit` and `WV_inj`: the value matrices of a layer, together, are invertible. -/
theorem WV_unit : Generically fun p : Point N T => ∀ b,
    ∃ U : Fin N.H → Matrix N.Head (Fin N.d) ℝ,
      (∀ i i', U i * mWV p.1 b i' = if i = i' then 1 else 0) ∧ ∑ i, mWV p.1 b i * U i = 1 := by
  refine .all fun b => (generically_matrix (A := fun p : Point N T =>
    Matrix.of fun a (y : Fin N.H × N.Head) => p.1 (.WV b y.1 a y.2))
    (fun a y => by simp only [Matrix.of_apply]; fun_prop) (copies N, 0) fun v hv => ?_).mono
      fun p hp => exists_blocks (slot N) (W := fun i => mWV p.1 b i) hp
  funext y
  simpa [Matrix.mulVec, dotProduct, copies, block] using congrFun hv (slot N y)

/-- `WO_unit` and `WO_surj`: the output matrices of a layer, together, are invertible. -/
theorem WO_unit : Generically fun p : Point N T => ∀ b,
    ∃ R : Fin N.H → Matrix (Fin N.d) N.Head ℝ,
      (∀ i i', mWO p.1 b i * R i' = if i = i' then 1 else 0) ∧ ∑ i, R i * mWO p.1 b i = 1 := by
  refine .all fun b => (generically_matrix (A := fun p : Point N T =>
    Matrix.of fun a (y : Fin N.H × N.Head) => p.1 (.WO b y.1 y.2 a))
    (fun a y => by simp only [Matrix.of_apply]; fun_prop) (copies N, 0) fun v hv => ?_).mono
      fun p hp => ?_
  · funext y
    simpa [Matrix.mulVec, dotProduct, copies, block] using congrFun hv (slot N y)
  · -- transpose the matrices
    obtain ⟨U, h1, h2⟩ := exists_blocks (slot N) (W := fun i => (mWO p.1 b i)ᵀ) hp
    refine ⟨fun i => (U i)ᵀ, fun i i' => ?_, ?_⟩
    · have h3 := congrArg Matrix.transpose (h1 i' i)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h3
      rw [h3]
      by_cases hi : i = i'
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · have h3 := congrArg Matrix.transpose h2
      simpa only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one] using h3

/-- `inv_scale_heads`: the column `1/s_0` uses the value matrices of all heads. -/
theorem inv_scale_heads [NeZero N.B] (hp : 0 < N.p) :
    Generically fun p : Point N T => ∀ i (w : Fin N.H → N.Head → ℝ),
      (p.2 0 none)⁻¹ = ∑ i', mWV p.1 0 i' *ᵥ w i' → w i ≠ 0 := by
  refine .all fun i => ?_
  -- the map `(c, w) ↦ (c 𝟏 - s₀ ⊙ ∑ W_{V,i'} w_{i'}, w_i)` has the kernel zero
  refine (mod_ne.and (generically_ker (L := fun (p : Point N T)
      (v : ℝ × (Fin N.H → N.Head → ℝ)) =>
      ((fun a => v.1 - p.2 0 none a * ∑ i', ∑ x, mWV p.1 0 i' a x * v.2 i' x, v.2 i) :
        (Fin N.d → ℝ) × (N.Head → ℝ))) (fun p => ⟨fun v w => ?_, fun c v => ?_⟩) (fun v => ?_)
      (copies N, fun _ _ _ => 1) fun v hv => ?_)).mono fun p hp w hw hi => ?_
  · refine Prod.ext (funext fun a => ?_) rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · refine Prod.ext (funext fun a => ?_) rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
    congr 1
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun x _ => by ring
  · refine ContDiff.prodMk (contDiff_pi.2 fun a => ?_) contDiff_const
    simp only [mWV, Matrix.of_apply]
    fun_prop
  · -- at the witness the entry at the coordinate `x` of the head `i'` is `c - w_{i'} x`
    have h1 : ∀ i' x, v.1 - v.2 i' x = 0 := by
      intro i' x
      have h2 := congrFun (congrArg Prod.fst hv) (slot N (i', x))
      simpa [mWV, copies, block, slot_eq, Finset.sum_ite_irrel, ite_and] using h2
    have h3 : v.2 i = 0 := congrArg Prod.snd hv
    have h4 : v.1 = 0 := by
      have h5 := h1 i (⟨0, hp⟩, 0)
      rwa [h3, Pi.zero_apply, sub_zero] at h5
    refine Prod.ext h4 (funext fun i' => funext fun x => ?_)
    have h5 := h1 i' x
    rw [h4, zero_sub, neg_eq_zero] at h5
    exact h5
  · -- `(1, w)` is in the kernel
    have h1 := hp.2 (1, w) (Prod.ext (funext fun a => ?_) hi)
    · exact one_ne_zero (congrArg Prod.fst h1)
    · have h2 := congrFun hw a
      rw [Finset.sum_apply] at h2
      have h3 : (p.2 0 none a)⁻¹ = ∑ i', ∑ x, mWV p.1 0 i' a x * w i' x := h2
      show 1 - p.2 0 none a * ∑ i', ∑ x, mWV p.1 0 i' a x * w i' x = 0
      rw [← h3, mul_inv_cancel₀ (hp.1 0 none a), sub_self]

/-- `gate_row`: `1/g` is not in the row space of the output matrix of one head. -/
theorem gate_row [NeZero N.B] (hp : 0 < N.p) (hH : 2 ≤ N.H) :
    Generically fun p : Point N T => ∀ (j : T) i (r : N.Head → ℝ) (c : ℝ),
      r ᵥ* mWO p.1 0 i = c • (p.2 1 (some j))⁻¹ → c = 0 := by
  refine .all fun j => .all fun i => ?_
  obtain ⟨i', hi'⟩ := exists_other hH i
  -- the map `(r, c) ↦ (r W_O) ⊙ g - c 𝟏` has the kernel zero
  refine (mod_ne.and (generically_ker (L := fun (p : Point N T) (v : (N.Head → ℝ) × ℝ) =>
      (fun a => (∑ x, v.1 x * mWO p.1 0 i x a) * p.2 1 (some j) a - v.2 : Fin N.d → ℝ))
      (fun p => ⟨fun v w => ?_, fun c v => ?_⟩) (fun v => ?_)
      (copies N, fun _ _ _ => 1) fun v hv => ?_)).mono fun p hp r c hr => ?_
  · funext a
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext a
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc,
      ← Finset.mul_sum]
  · refine contDiff_pi.2 fun a => ?_
    simp only [mWO, Matrix.of_apply]
    fun_prop
  · have h1 : ∀ i'' x, (if i'' = i then v.1 x else 0) - v.2 = 0 := by
      intro i'' x
      have h2 := congrFun hv (slot N (i'', x))
      by_cases h : i'' = i
      · subst h
        simpa [mWO, copies, block, slot_eq] using h2
      · simpa [mWO, copies, block, slot_eq, h] using h2
    have h3 : v.2 = 0 := by simpa [hi'.symm] using h1 i' (⟨0, hp⟩, 0)
    refine Prod.ext (funext fun x => ?_) h3
    simpa [h3] using h1 i x
  · have h1 := hp.2 (r, c) (funext fun a => ?_)
    · exact congrArg Prod.snd h1
    · have h2 : ∑ x, r x * mWO p.1 0 i x a = c * (p.2 1 (some j) a)⁻¹ := congrFun hr a
      show (∑ x, r x * mWO p.1 0 i x a) * p.2 1 (some j) a - c = 0
      rw [h2, mul_assoc, inv_mul_cancel₀ (hp.1 1 (some j) a), mul_one, sub_self]

/-- `scale_span`: without one entry, the scales of the timesteps span everything. -/
theorem scale_span [DecidableEq T] (hT : N.d ≤ Fintype.card T + 1) :
    Generically fun p : Point N T => ∀ i (c : Fin N.d → ℝ), c i = 0 →
      (∀ j : T, p.2 0 (some j) ⬝ᵥ c = 0) → c = 0 := by
  refine .all fun i => ?_
  obtain ⟨ψ, hψ, hi⟩ := exists_place hT i
  refine (generically_ker (L := fun (p : Point N T) (c : Fin N.d → ℝ) =>
      ((c i, fun j => ∑ a, p.2 0 (some j) a * c a) : ℝ × (T → ℝ)))
      (fun p => ⟨fun v w => ?_, fun c v => ?_⟩) (fun v => ?_)
      (0, fun _ j a => if ψ a = j then 1 else 0) fun v hv => ?_).mono
        fun p hp c h0 hc => hp c (Prod.ext h0 (funext hc))
  · refine Prod.ext rfl (funext fun j => ?_)
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Prod.snd_add]
  · refine Prod.ext rfl (funext fun j => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_snd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · refine ContDiff.prodMk contDiff_const (contDiff_pi.2 fun j => ?_)
    fun_prop
  · funext a
    by_cases ha : a = i
    · rw [ha]
      exact congrArg Prod.fst hv
    · -- the coordinate `a` belongs to a timestep `j`
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h => ha (hψ (h.trans hi.symm))
      have h1 := congrFun (congrArg Prod.snd hv) j
      simpa [← hj, hψ.eq_iff] using h1

/-- `E_cols`: the columns of `E P` are pairwise independent. -/
theorem E_cols (hd : 9 ≤ N.d) (hI : 2 ≤ N.dIn) : Generically fun p : Point N T => ∀ i j, i ≠ j →
    LinearIndependent ℝ
      ![(mE p.1 * centering (Fin N.d))ᵀ i, (mE p.1 * centering (Fin N.d))ᵀ j] := by
  refine .all fun i => .all fun j => generically_imp fun hij => ?_
  -- a third coordinate `l`, and two rows of `E`
  obtain ⟨l, hl⟩ := exists_third (by omega) i j
  let u₀ : Fin N.dIn := ⟨0, by omega⟩
  let u₁ : Fin N.dIn := ⟨1, by omega⟩
  have hu : u₁ ≠ u₀ := fun h => one_ne_zero (congrArg Fin.val h)
  let θ : N.Wts := fun e => match e with
    | .E a x => if a = u₀ then diff i l x else if a = u₁ then diff j l x else 0
    | _ => 0
  -- the rows of the witness have the sum zero
  have h0 : ∀ x, (mE θ * centering (Fin N.d)) u₀ x = diff i l x := fun x =>
    congrFun (show (mE θ u₀) ᵥ* centering (Fin N.d) = diff i l by
      have h1 : mE θ u₀ = diff i l := by
        funext x
        simp [mE, θ]
      rw [h1, vecMul_centering_eq (sum_diff i l)]) x
  have h1 : ∀ x, (mE θ * centering (Fin N.d)) u₁ x = diff j l x := fun x =>
    congrFun (show (mE θ u₁) ᵥ* centering (Fin N.d) = diff j l by
      have h1 : mE θ u₁ = diff j l := by
        funext x
        simp [mE, θ, hu]
      rw [h1, vecMul_centering_eq (sum_diff j l)]) x
  refine generically_li (f := fun p : Point N T =>
    ![(mE p.1 * centering (Fin N.d))ᵀ i, (mE p.1 * centering (Fin N.d))ᵀ j]) (fun k a => ?_)
    (θ, 0) (li_two u₀ u₁ ?_)
  · fin_cases k <;>
    · simp only [Matrix.transpose_apply, Matrix.mul_apply, mE, Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
  · simp only [Matrix.transpose_apply, h0, h1]
    simp [diff, hij, hij.symm, Ne.symm hl.1, Ne.symm hl.2]

/-- **Any three rows** of a matrix with at least three columns are independent at one matrix. -/
theorem exists_li_rows {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] {o₀ o₁ o₂ : ι} (h₀₁ : o₀ ≠ o₁)
    (h₀₂ : o₀ ≠ o₂) (h₁₂ : o₁ ≠ o₂) {i j l : κ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ M : Matrix κ ι ℝ, LinearIndependent ℝ ![M i, M j, M l] := by
  refine ⟨Matrix.of fun a o => if a = i then (if o = o₀ then 1 else 0)
    else if a = j then (if o = o₁ then 1 else 0) else if o = o₂ then 1 else 0,
    li_three o₀ o₁ o₂ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  simp [hij.symm, hil.symm, hjl.symm, h₀₁, h₀₂, h₁₂]

/-- Three different indices. -/
theorem exists_three_indices {n : ℕ} (hn : 3 ≤ n) :
    ∃ o₀ o₁ o₂ : Fin n, o₀ ≠ o₁ ∧ o₀ ≠ o₂ ∧ o₁ ≠ o₂ :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩

/-- `D_rows`: any three rows of `D` are independent. -/
theorem D_rows (hO : 3 ≤ N.dOut) : Generically fun p : Point N T => ∀ i j l, i ≠ j → i ≠ l →
    j ≠ l → LinearIndependent ℝ ![mD p.1 i, mD p.1 j, mD p.1 l] := by
  refine .all fun i => .all fun j => .all fun l => generically_imp fun hij => generically_imp
    fun hil => generically_imp fun hjl => ?_
  obtain ⟨o₀, o₁, o₂, h₀₁, h₀₂, h₁₂⟩ := exists_three_indices hO
  obtain ⟨M, hM⟩ := exists_li_rows h₀₁ h₀₂ h₁₂ hij hil hjl
  refine generically_li (f := fun p : Point N T => ![mD p.1 i, mD p.1 j, mD p.1 l])
    (fun k a => ?_) (fun e => match e with
      | .D a o => M a o
      | _ => 0, 0) hM
  fin_cases k <;>
  · show ContDiff ℝ ⊤ fun p : Point N T => p.1 _
    fun_prop

/-- `gate_rows`: any three rows of the gate matrix are independent. -/
theorem gate_rows (hh : 3 ≤ N.hid) : Generically fun p : Point N T => ∀ b i j l, i ≠ j → i ≠ l →
    j ≠ l → LinearIndependent ℝ ![mGate p.1 b i, mGate p.1 b j, mGate p.1 b l] := by
  refine .all fun b => .all fun i => .all fun j => .all fun l => generically_imp fun hij =>
    generically_imp fun hil => generically_imp fun hjl => ?_
  obtain ⟨o₀, o₁, o₂, h₀₁, h₀₂, h₁₂⟩ := exists_three_indices hh
  obtain ⟨M, hM⟩ := exists_li_rows h₀₁ h₀₂ h₁₂ hij hil hjl
  refine generically_li (f := fun p : Point N T => ![mGate p.1 b i, mGate p.1 b j, mGate p.1 b l])
    (fun k a => ?_) (fun e => match e with
      | .gate _ a o => M a o
      | _ => 0, 0) hM
  fin_cases k <;>
  · show ContDiff ℝ ⊤ fun p : Point N T => p.1 _
    fun_prop

/-- `output_cols`: any three columns of the output matrix of a SwiGLU layer are independent. -/
theorem output_cols (hh : 3 ≤ N.hid) : Generically fun p : Point N T => ∀ b i j l, i ≠ j →
    i ≠ l → j ≠ l →
    LinearIndependent ℝ ![(mOutput p.1 b)ᵀ i, (mOutput p.1 b)ᵀ j, (mOutput p.1 b)ᵀ l] := by
  refine .all fun b => .all fun i => .all fun j => .all fun l => generically_imp fun hij =>
    generically_imp fun hil => generically_imp fun hjl => ?_
  obtain ⟨o₀, o₁, o₂, h₀₁, h₀₂, h₁₂⟩ := exists_three_indices hh
  obtain ⟨M, hM⟩ := exists_li_rows h₀₁ h₀₂ h₁₂ hij hil hjl
  refine generically_li (f := fun p : Point N T =>
    ![(mOutput p.1 b)ᵀ i, (mOutput p.1 b)ᵀ j, (mOutput p.1 b)ᵀ l])
    (fun k a => ?_) (fun e => match e with
      | .output _ o a => M a o
      | _ => 0, 0) hM
  fin_cases k <;>
  · show ContDiff ℝ ⊤ fun p : Point N T => p.1 _
    fun_prop

/-- `T_onto`: `[γ] T₁` has the rank `d`. -/
theorem T_onto (ht : N.d ≤ N.text) : Generically fun p : Point N T =>
    Function.Surjective fun u : Fin N.text → ℝ =>
      u ᵥ* (diagonal (fun a => p.1 (.gain a)) * mT₁ p.1) := by
  -- the first rows of `T₁` are the identity
  refine (generically_matrix (A := fun p : Point N T =>
    diagonal (fun a => p.1 (.gain a)) * mT₁ p.1) (fun a j => ?_) (fun e => match e with
      | .gain _ => 1
      | .T₁ a j => if a = Fin.castLE ht j then 1 else 0
      | _ => 0, 0) fun v hv => ?_).mono fun p hp y => ?_
  · simp only [Matrix.diagonal_mul, mT₁, Matrix.of_apply]
    fun_prop
  · funext j
    have h1 := congrFun hv (Fin.castLE ht j)
    simpa [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mT₁, Matrix.mulVec, dotProduct] using h1
  · obtain ⟨B, hB⟩ := exists_left_inverse hp
    exact ⟨y ᵥ* B, by
      show (y ᵥ* B) ᵥ* _ = y
      rw [Matrix.vecMul_vecMul, hB, Matrix.vecMul_one]⟩

/-- `T₂_unit`: `T₂` is invertible. -/
theorem T₂_unit : Generically fun p : Point N T => IsUnit (mT₂ p.1) := by
  refine (generically_ne_zero (G := fun p : Point N T => (mT₂ p.1).det) ?_ (x₀ := (fun e =>
    match e with
      | .T₂ i j => (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i j
      | _ => 0, 0)) ?_).mono fun p hp =>
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hp)
  · simp only [Matrix.det_apply', mT₂, Matrix.of_apply]
    fun_prop
  · show (1 : Matrix (Fin N.d) (Fin N.d) ℝ).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero

/-- `T₂_row`: `𝟏^⊤ T₂⁻¹` has no zero. -/
theorem T₂_row : Generically fun p : Point N T => ∀ q : Fin N.d → ℝ, q ᵥ* mT₂ p.1 = 1 →
    ∀ j, q j ≠ 0 := by
  suffices h : Generically fun p : Point N T => ∀ j, ∀ q : Fin N.d → ℝ, q ᵥ* mT₂ p.1 = 1 →
      q j ≠ 0 from h.mono fun p hp q hq j => hp j q hq
  refine .all fun j => ?_
  -- the map `(q, c) ↦ (q T₂ - c 𝟏, q_j)` has the kernel zero
  refine (generically_ker (L := fun (p : Point N T) (v : (Fin N.d → ℝ) × ℝ) =>
      ((fun a => ∑ i, v.1 i * mT₂ p.1 i a - v.2, v.1 j) : (Fin N.d → ℝ) × ℝ))
      (fun p => ⟨fun v w => ?_, fun c v => ?_⟩) (fun v => ?_)
      (fun e => match e with
        | .T₂ i j => (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i j
        | _ => 0, 0) fun v hv => ?_).mono fun p hp q hq hj => ?_
  · refine Prod.ext (funext fun a => ?_) rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · refine Prod.ext (funext fun a => ?_) rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc,
      ← Finset.mul_sum]
  · refine ContDiff.prodMk (contDiff_pi.2 fun a => ?_) contDiff_const
    simp only [mT₂, Matrix.of_apply]
    fun_prop
  · have h1 : ∀ a, v.1 a - v.2 = 0 := fun a => by
      simpa [mT₂, Matrix.one_apply] using congrFun (congrArg Prod.fst hv) a
    have h2 : v.1 j = 0 := congrArg Prod.snd hv
    have h3 : v.2 = 0 := by simpa [h2] using h1 j
    refine Prod.ext (funext fun a => ?_) h3
    simpa [h3] using h1 a
  · have h1 := hp (q, 1) (Prod.ext (funext fun a => ?_) hj)
    · exact one_ne_zero (congrArg Prod.snd h1)
    · have h2 : ∑ i, q i * mT₂ p.1 i a = 1 := congrFun hq a
      show ∑ i, q i * mT₂ p.1 i a - 1 = 0
      rw [h2, sub_self]

/-- `WQ_rank`: the matrices of the queries have full rank. -/
theorem WQ_rank : Generically fun p : Point N T => ∀ b i,
    (mWQ p.1 b i).rank = Fintype.card N.Head := by
  refine .all fun b => .all fun i => (generically_matrix (A := fun p : Point N T => mWQ p.1 b i)
    (fun a x => by simp only [mWQ, Matrix.of_apply]; fun_prop) (copies N, 0) fun v hv => ?_).mono
      fun p hp => ?_
  · funext x
    have h1 : (block N i *ᵥ v) (slot N (i, x)) = 0 := congrFun hv _
    simpa [block_mulVec] using h1
  · rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 hp),
      Module.finrank_fintype_fun_eq_card]

/-- If `P [s] W` has the kernel zero, then `y ↦ y W` takes all values at the rows `y` with
`∑ y_i / s_i = 0`. -/
theorem onto_of_ker (hd : 0 < N.d) {s : Fin N.d → ℝ} (hs : ∀ i, s i ≠ 0)
    {W : Matrix (Fin N.d) N.Head ℝ}
    (h : ∀ v, (centering (Fin N.d) * (diagonal s * W)) *ᵥ v = 0 → v = 0) (k : N.Head → ℝ) :
    ∃ y : Fin N.d → ℝ, y ⬝ᵥ s⁻¹ = 0 ∧ y ᵥ* W = k := by
  have : Nonempty (Fin N.d) := ⟨⟨0, hd⟩⟩
  obtain ⟨B, hB⟩ := exists_left_inverse h
  refine ⟨(k ᵥ* B) ᵥ* centering (Fin N.d) ᵥ* diagonal s, ?_, ?_⟩
  · rw [← sum_vecMul_centering (k ᵥ* B)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.vecMul_diagonal, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ (hs a), mul_one]
  · rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hB, Matrix.vecMul_one]

/-- The matrix `P W` of a head that copies its coordinates has the kernel zero. -/
theorem ker_block (hp : 0 < N.p) (hH : 2 ≤ N.H) (i : Fin N.H) (v : N.Head → ℝ)
    (h : (centering (Fin N.d) * (diagonal (fun _ : Fin N.d => (1 : ℝ)) * block N i)) *ᵥ v = 0) :
    v = 0 := by
  obtain ⟨i', hi'⟩ := exists_other hH i
  rw [Matrix.diagonal_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h
  funext x
  -- all entries of `W v` are equal, and one is zero
  have h1 := eq_of_centering_mulVec h (slot N (i, x)) (slot N (i', (⟨0, hp⟩, 0)))
  simpa [block_mulVec, hi'.symm] using h1

/-- `WK_onto`: the rows `y` with `∑ y_i / s_{0,i} = 0` have all keys. -/
theorem WK_onto (hd : 0 < N.d) (hp : 0 < N.p) (hH : 2 ≤ N.H) : Generically fun p : Point N T =>
    ∀ b i (k : N.Head → ℝ), ∃ y : Fin N.d → ℝ,
      y ⬝ᵥ (p.2 0 none)⁻¹ = 0 ∧ y ᵥ* mWK p.1 b i = k := by
  refine .all fun b => .all fun i => (mod_ne.and (generically_matrix (A := fun p : Point N T =>
    centering (Fin N.d) * (diagonal (p.2 0 none) * mWK p.1 b i)) (fun a x => ?_)
      (copies N, fun _ _ _ => 1) fun v hv => ker_block hp hH i v hv)).mono
        fun p h => onto_of_ker hd (h.1 0 none) h.2
  simp only [Matrix.mul_apply, mWK, Matrix.of_apply]
  fun_prop

/-- `WQ_onto`: the rows `y` with `∑ y_i / s_{j,i} = 0` have all queries. -/
theorem WQ_onto (hd : 0 < N.d) (hp : 0 < N.p) (hH : 2 ≤ N.H) : Generically fun p : Point N T =>
    ∀ b i (j : T) (k : N.Head → ℝ), ∃ y : Fin N.d → ℝ,
      y ⬝ᵥ (p.2 0 (some j))⁻¹ = 0 ∧ y ᵥ* mWQ p.1 b i = k := by
  refine .all fun b => .all fun i => .all fun j => (mod_ne.and (generically_matrix
    (A := fun p : Point N T => centering (Fin N.d) * (diagonal (p.2 0 (some j)) * mWQ p.1 b i))
      (fun a x => ?_) (copies N, fun _ _ _ => 1) fun v hv => ker_block hp hH i v hv)).mono
        fun p h => onto_of_ker hd (h.1 0 (some j)) h.2
  simp only [Matrix.mul_apply, mWQ, Matrix.of_apply]
  fun_prop

/-- `WV_top`: the first rows of a value matrix determine its symmetry. -/
theorem WV_top (hH : 0 < N.H) : Generically fun p : Point N T => ∀ b i
    (X : Matrix N.Head N.Head ℝ),
    (∀ (a : Fin N.d) x, (a : ℕ) < 2 * N.p → (mWV p.1 b i * X) a x = 0) → X = 0 := by
  have hle : 2 * N.p ≤ N.d := Nat.le_mul_of_pos_left _ hH
  -- the coordinate `x` of a head as one of the first `2 p` rows
  let row : N.Head → Fin N.d := fun x => ⟨2 * (x.1 : ℕ) + (x.2 : ℕ), by omega⟩
  have hrow : ∀ x y, row x = row y ↔ x = y := by
    intro x y
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 : 2 * (x.1 : ℕ) + (x.2 : ℕ) = 2 * (y.1 : ℕ) + (y.2 : ℕ) := congrArg Fin.val h
    ext <;> omega
  refine .all fun b => .all fun i => (generically_matrix (A := fun p : Point N T =>
    Matrix.of fun y x => p.1 (.WV b i (row y) x)) (fun y x => by
      simp only [Matrix.of_apply]; fun_prop) (fun e => match e with
        | .WV _ _ a x => if a = row x then 1 else 0
        | _ => 0, 0) fun v hv => ?_).mono fun p hp X hX => ?_
  · funext y
    simpa [Matrix.mulVec, dotProduct, hrow] using congrFun hv y
  · -- every column of `X` is in the kernel
    ext x' x
    refine congrFun (hp (fun x' => X x' x) (funext fun y => ?_)) x'
    exact hX (row y) x (by
      show 2 * (y.1 : ℕ) + (y.2 : ℕ) < 2 * N.p
      omega)

end Matrices

end Diffusion.Qwen21.Design.GenericFields
