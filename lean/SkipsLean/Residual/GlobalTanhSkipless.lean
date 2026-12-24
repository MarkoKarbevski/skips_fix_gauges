import SkipsLean.Generic.TanhUnits
import SkipsLean.Generic.Params
import SkipsLean.Network.Blocks
import SkipsLean.Network.Analytic
import SkipsLean.OneBlock.Tanh
import SkipsLean.Dimension.Space

/-!
# Skipless networks of `tanh` layers are globally identifiable

Paper (extended abstract): Appendix B, "Global form for `tanh` layers": "Without skips, the same
argument with the products `E W_read^1`, `W_write^{ℓ-1} W_read^ℓ` and `W_write^L D` gives one
change of basis at each hidden state […]."

"Two generic parameters" are two elements of a set of full measure. `T` is the set of tokens; the
layers act on each token alone. The proof goes from the first layer to the last. At generic weights
the function determines the columns of `E W_read^1` up to their order and their signs, and the
outputs of the first layer are then free variables (`Generic/TanhUnits.lean`). So the rest of the
network is a network with one layer less, whose input is the output of the first layer and whose
embedding is `W_write^1`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The network after a hidden state -/

/-- The output of the layers `R ℓ`, `W ℓ` and of the readout `D`, as a function of the row `h` of
the first hidden state: the first layer is taken off, and the rest is again such a network. -/
private noncomputable def psi_gts {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (_ : ∀ ℓ, Fintype (hid ℓ)) (_ : ∀ ℓ, Matrix d (hid ℓ) ℝ) (_ : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (_ : Matrix d dOut ℝ) (_ : d → ℝ), dOut → ℝ
  | 0, _, _, _, _, D, h => h ᵥ* D
  | L + 1, hid, F, R, W, D, h =>
    psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ) (fun ℓ => W ℓ.succ) D
      ((fun i => Real.tanh ((h ᵥ* R 0) i)) ᵥ* W 0)

/-- The derivative of `psi_gts` at `h` in the direction `v`, as an explicit formula. -/
private noncomputable def dpsi_gts {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (_ : ∀ ℓ, Fintype (hid ℓ)) (_ : ∀ ℓ, Matrix d (hid ℓ) ℝ) (_ : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (_ : Matrix d dOut ℝ) (_ _ : d → ℝ), dOut → ℝ
  | 0, _, _, _, _, D, _, v => v ᵥ* D
  | L + 1, hid, F, R, W, D, h, v =>
    dpsi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ) (fun ℓ => W ℓ.succ) D
      ((fun i => Real.tanh ((h ᵥ* R 0) i)) ᵥ* W 0)
      ((fun i => (1 - Real.tanh ((h ᵥ* R 0) i) ^ 2) * (v ᵥ* R 0) i) ᵥ* W 0)

/-- Helper: a sequence of rows in which every row is the output of the next layer ends in the
output of the network. -/
private theorem psi_eq_gts {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (F : ∀ ℓ, Fintype (hid ℓ)) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ) (W : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (D : Matrix d dOut ℝ) (h : Fin (L + 1) → d → ℝ),
    (∀ ℓ : Fin L, h ℓ.succ = (fun i => Real.tanh ((h ℓ.castSucc ᵥ* R ℓ) i)) ᵥ* W ℓ) →
      psi_gts L hid F R W D (h 0) = h (Fin.last L) ᵥ* D
  | 0, _, _, _, _, _, _, _ => rfl
  | L + 1, hid, F, R, W, D, h, hh => by
    have h1 := psi_eq_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
      (fun ℓ => W ℓ.succ) D (fun k => h k.succ) fun ℓ => hh ℓ.succ
    rw [psi_gts]
    exact (congrArg _ (hh 0).symm).trans h1

/-- Helper: a coordinate of a row times a matrix is analytic in a parameter `p`. -/
private theorem analytic_vecMul_gts {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m n : Type} [Fintype m] {h : P → m → ℝ} {M : P → Matrix m n ℝ}
    (hh : ∀ b, AnalyticOnNhd ℝ (fun p => h p b) Set.univ)
    (hM : ∀ b i, AnalyticOnNhd ℝ (fun p => M p b i) Set.univ) (i : n) :
    AnalyticOnNhd ℝ (fun p => (h p ᵥ* M p) i) Set.univ := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.analyticOnNhd_fun_sum _ fun b _ => (hh b).mul (hM b i)

/-- Helper: the network and its derivative are analytic in a parameter `p`, if the weights, the
hidden state `h` and the direction `v` are. -/
private theorem analytic_psi_gts {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (F : ∀ ℓ, Fintype (hid ℓ)) (R : P → ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : P → ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : P → Matrix d dOut ℝ) (h v : P → d → ℝ),
    (∀ ℓ b i, AnalyticOnNhd ℝ (fun p => R p ℓ b i) Set.univ) →
    (∀ ℓ i b, AnalyticOnNhd ℝ (fun p => W p ℓ i b) Set.univ) →
    (∀ b r, AnalyticOnNhd ℝ (fun p => D p b r) Set.univ) →
    (∀ b, AnalyticOnNhd ℝ (fun p => h p b) Set.univ) →
    (∀ b, AnalyticOnNhd ℝ (fun p => v p b) Set.univ) → ∀ r,
      AnalyticOnNhd ℝ (fun p => psi_gts L hid F (R p) (W p) (D p) (h p) r) Set.univ ∧
      AnalyticOnNhd ℝ (fun p => dpsi_gts L hid F (R p) (W p) (D p) (h p) (v p) r) Set.univ
  | 0, _, _, _, _, _, _, _, _, _, hD, hh, hv, r =>
    ⟨analytic_vecMul_gts hh hD r, analytic_vecMul_gts hv hD r⟩
  | L + 1, hid, F, R, W, D, h, v, hR, hW, hD, hh, hv, r => by
    -- the first layer: `tanh` of the hidden units, and its derivative
    have h1 : ∀ i, AnalyticOnNhd ℝ (fun p => Real.tanh ((h p ᵥ* R p 0) i)) Set.univ := fun i =>
      analyticOnNhd_tanh.comp (analytic_vecMul_gts hh (hR 0) i) (Set.mapsTo_univ _ _)
    have h2 : ∀ i, AnalyticOnNhd ℝ
        (fun p => (1 - Real.tanh ((h p ᵥ* R p 0) i) ^ 2) * (v p ᵥ* R p 0) i) Set.univ := fun i =>
      (analyticOnNhd_const.sub ((h1 i).pow 2)).mul (analytic_vecMul_gts hv (hR 0) i)
    exact analytic_psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun p ℓ => R p ℓ.succ)
      (fun p ℓ => W p ℓ.succ) D _ _ (fun ℓ => hR ℓ.succ) (fun ℓ => hW ℓ.succ) hD
      (fun b => analytic_vecMul_gts h1 (hW 0) b) (fun b => analytic_vecMul_gts h2 (hW 0) b) r

/-- Helper: the derivative of a row times a matrix along a curve. -/
private theorem hasDerivAt_vecMul_gts {m n : Type} [Fintype m] {γ : ℝ → m → ℝ} {v : m → ℝ}
    {τ : ℝ} (hγ : ∀ b, HasDerivAt (fun t => γ t b) (v b) τ) (M : Matrix m n ℝ) (i : n) :
    HasDerivAt (fun t => (γ t ᵥ* M) i) ((v ᵥ* M) i) τ := by
  simp only [Matrix.vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun b _ => (hγ b).mul_const _

/-- Helper: `dpsi_gts` is the derivative of the network along a curve. -/
private theorem hasDerivAt_psi_gts {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (F : ∀ ℓ, Fintype (hid ℓ)) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ) (W : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (D : Matrix d dOut ℝ) (γ : ℝ → d → ℝ) (v : d → ℝ) (τ : ℝ),
    (∀ b, HasDerivAt (fun t => γ t b) (v b) τ) → ∀ r,
      HasDerivAt (fun t => psi_gts L hid F R W D (γ t) r)
        (dpsi_gts L hid F R W D (γ τ) v r) τ
  | 0, _, _, _, _, D, _, _, _, hγ, r => hasDerivAt_vecMul_gts hγ D r
  | L + 1, hid, F, R, W, D, γ, v, τ, hγ, r => by
    have h1 : ∀ i, HasDerivAt (fun t => Real.tanh ((γ t ᵥ* R 0) i))
        ((1 - Real.tanh ((γ τ ᵥ* R 0) i) ^ 2) * (v ᵥ* R 0) i) τ := by
      intro i
      have h2 := (hasDerivAt_tanh ((γ τ ᵥ* R 0) i)).comp τ (hasDerivAt_vecMul_gts hγ (R 0) i)
      exact h2
    exact hasDerivAt_psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
      (fun ℓ => W ℓ.succ) D _ _ τ (fun b => hasDerivAt_vecMul_gts h1 (W 0) b) r

/-- Helper: a row with positive entries times a matrix with positive entries is positive. -/
private theorem vecMul_pos_gts {m n : Type} [Fintype m] [Nonempty m] {v : m → ℝ}
    {M : Matrix m n ℝ} (hv : ∀ b, 0 < v b) (hM : ∀ b i, 0 < M b i) (i : n) :
    0 < (v ᵥ* M) i :=
  Finset.sum_pos (fun b _ => mul_pos (hv b) (hM b i)) Finset.univ_nonempty

/-- Helper: at weights with positive entries the derivative in a positive direction is positive. -/
private theorem dpsi_pos_gts {d dOut : Type} [Fintype d] [Nonempty d] : ∀ (L : ℕ)
    (hid : Fin L → Type) (F : ∀ ℓ, Fintype (hid ℓ)) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) (h v : d → ℝ), (∀ ℓ, Nonempty (hid ℓ)) →
    (∀ ℓ b i, 0 < R ℓ b i) → (∀ ℓ i b, 0 < W ℓ i b) → (∀ b r, 0 < D b r) → (∀ b, 0 < v b) →
      ∀ r, 0 < dpsi_gts L hid F R W D h v r
  | 0, _, _, _, _, _, _, _, _, _, _, hD, hv, r => vecMul_pos_gts hv hD r
  | L + 1, hid, F, R, W, D, h, v, hne, hR, hW, hD, hv, r => by
    have h0 := hne 0
    refine dpsi_pos_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
      (fun ℓ => W ℓ.succ) D _ _ (fun ℓ => hne ℓ.succ) (fun ℓ => hR ℓ.succ) (fun ℓ => hW ℓ.succ) hD
      (fun b => vecMul_pos_gts (fun i => mul_pos ?_ (vecMul_pos_gts hv (hR 0) i)) (hW 0) b) r
    exact sub_pos.2 (Real.tanh_sq_lt_one _)

/-! ### Linear algebra, permutations and signs -/

/-- Helper: two factorizations `A B = A' B'` through `ℝ^d` differ by one invertible matrix, when
`A` has a left inverse and `B` a right inverse. -/
private theorem factor_gts {d m n : Type*} [Fintype d] [DecidableEq d] [Fintype m] [Fintype n]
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

/-- Helper: a matrix with `d` columns has a left inverse if `d` of its rows form an invertible
matrix. -/
private theorem exists_left_inverse_gts {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]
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
private theorem exists_right_inverse_gts {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]
    (B : Matrix d n ℝ) (c : d ↪ n) (h : IsUnit (B.submatrix id c).det) :
    ∃ Br : Matrix n d ℝ, B * Br = 1 := by
  classical
  refine ⟨(1 : Matrix n n ℝ).submatrix id c * (B.submatrix id c)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  have h1 : B * (1 : Matrix n n ℝ).submatrix id c = B.submatrix id c := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, Matrix.mul_nonsing_inv _ h]

/-- The rows of `X`, permuted by `p` and with the signs `σ`. -/
private def rowS_gts {m n : Type} (σ : m → ℝ) (p : m ≃ m) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i a => σ i * X (p i) a

/-- The columns of `X`, permuted by `p` and with the signs `σ`. -/
private def colS_gts {m n : Type} (σ : n → ℝ) (p : n ≃ n) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun a i => σ i * X a (p i)

/-- Helper: signed permuted columns of a product. -/
private theorem mul_colS_gts {l m n : Type} [Fintype m] (σ : n → ℝ) (p : n ≃ n)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (X * colS_gts σ p Y) j i = σ i * (X * Y) j (p i) := by
  simp only [Matrix.mul_apply, colS_gts, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: signed permuted rows of a product. -/
private theorem rowS_mul_gts {l m n : Type} [Fintype m] (σ : l → ℝ) (p : l ≃ l)
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) (j : l) (i : n) :
    (rowS_gts σ p X * Y) j i = σ j * (X * Y) (p j) i := by
  simp only [Matrix.mul_apply, rowS_gts, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: a sign squares to one. -/
private theorem sign_mul_self_gts {s : ℝ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Helper: a matrix from its signed permuted columns. -/
private theorem of_colS_gts {m n : Type} {σ : n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : n ≃ n)
    {X Y : Matrix m n ℝ} (h : colS_gts σ p X = Y) (a : m) (i : n) :
    X a (p i) = σ i * Y a i := by
  rw [← h]
  show X a (p i) = σ i * (σ i * X a (p i))
  rw [← mul_assoc, sign_mul_self_gts (hσ i), one_mul]

/-- Helper: the same for signed permuted rows. -/
private theorem of_rowS_gts {m n : Type} {σ : m → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : m ≃ m)
    {X Y : Matrix m n ℝ} (h : rowS_gts σ p X = Y) (i : m) (a : n) :
    X (p i) a = σ i * Y i a := by
  rw [← h]
  show X (p i) a = σ i * (σ i * X (p i) a)
  rw [← mul_assoc, sign_mul_self_gts (hσ i), one_mul]

/-! ### The generic conditions and the step from one layer to the next -/

/-- The columns of the matrix `P` are linearly independent over `ℚ`. -/
private def Indep_gts {m n : Type} (P : Matrix m n ℝ) : Prop :=
  LinearIndependent ℚ fun (i : n) (j : m) => P j i

/-- For every layer: at every corner `s` of the cube of its outputs, the derivative of the layers
after it in the direction of every hidden unit is not zero. -/
private def DerivNe_gts {d dOut : Type} [Fintype d] : ∀ (L : ℕ) (hid : Fin L → Type)
    (_ : ∀ ℓ, Fintype (hid ℓ)) (_ : ∀ ℓ, Matrix d (hid ℓ) ℝ) (_ : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (_ : Matrix d dOut ℝ), Prop
  | 0, _, _, _, _, _ => True
  | L + 1, hid, F, R, W, D =>
    (∀ s : hid 0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) → ∀ j, ∃ r,
      dpsi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
        (fun ℓ => W ℓ.succ) D (s ᵥ* W 0) (W 0 j) r ≠ 0) ∧
    DerivNe_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
      (fun ℓ => W ℓ.succ) D

/-- Helper: permutations and signs of the rows keep the columns independent over `ℚ`. -/
private theorem Indep_gts.rowS {l m n : Type} [Fintype m] [Fintype n] {σ : l → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (p : l ≃ l) {X : Matrix l m ℝ} {Y : Matrix m n ℝ}
    (h : Indep_gts (X * Y)) : Indep_gts (rowS_gts σ p X * Y) := by
  rw [Indep_gts, Fintype.linearIndependent_iff] at h ⊢
  intro q hq
  refine h q (funext fun k => ?_)
  -- row `k = p j` of the relation is `σ j` times row `j` of the given one
  have h1 := congrFun hq (p.symm k)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, rowS_mul_gts,
    Equiv.apply_symm_apply, Rat.smul_def] at h1 ⊢
  have h2 : σ (p.symm k) * ∑ i, (q i : ℝ) * (X * Y) k i = 0 := by
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 := sign_mul_self_gts (hσ (p.symm k))
    rw [h3, zero_mul] at h4
    exact absurd h4 zero_ne_one
  · exact h3

/-- Helper: the layers after a layer with the write `V` are analytic in the outputs `y` of its
hidden units. -/
private theorem analytic_after_gts {d dOut U : Type} [Fintype d] [Fintype dOut] [Fintype U]
    (L : ℕ) (hid : Fin L → Type) (F : ∀ ℓ, Fintype (hid ℓ)) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) (V : Matrix U d ℝ) :
    AnalyticOnNhd ℝ (fun y : U → ℝ => psi_gts L hid F R W D (y ᵥ* V)) Set.univ := by
  have h1 : ∀ i : U, AnalyticOnNhd ℝ (fun y : U → ℝ => y i) Set.univ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) i).analyticOnNhd _
  exact AnalyticOnNhd.pi fun r => (analytic_psi_gts L hid F (fun _ => R) (fun _ => W)
    (fun _ => D) (fun y : U → ℝ => y ᵥ* V) (fun _ _ => 0) (fun _ _ _ => analyticOnNhd_const)
    (fun _ _ _ => analyticOnNhd_const) (fun _ _ => analyticOnNhd_const)
    (fun b => analytic_vecMul_gts (M := fun _ => V) h1 (fun _ _ => analyticOnNhd_const) b)
    (fun _ => analyticOnNhd_const) r).1

/-- Helper: a nonzero `dpsi_gts` in the direction of the row `j` of `V` gives a nonzero partial
derivative in the output `y j`. -/
private theorem fderiv_after_ne_gts {d dOut U : Type} [Fintype d] [Fintype dOut] [Fintype U]
    [DecidableEq U] (L : ℕ) (hid : Fin L → Type) (F : ∀ ℓ, Fintype (hid ℓ))
    (R : ∀ ℓ, Matrix d (hid ℓ) ℝ) (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ)
    (V : Matrix U d ℝ) (s : U → ℝ) (j : U)
    (h : ∃ r, dpsi_gts L hid F R W D (s ᵥ* V) (V j) r ≠ 0) :
    fderiv ℝ (fun y : U → ℝ => psi_gts L hid F R W D (y ᵥ* V)) s (Pi.single j 1) ≠ 0 := by
  obtain ⟨r, hr⟩ := h
  intro h0
  have hdiff : DifferentiableAt ℝ (fun y : U → ℝ => psi_gts L hid F R W D (y ᵥ* V)) s :=
    (analytic_after_gts L hid F R W D V s (Set.mem_univ s)).differentiableAt
  -- the derivative along the line `s + t e_j`, computed in two ways
  have h1 : HasDerivAt (fun t : ℝ => psi_gts L hid F R W D
      ((s + t • Pi.single (M := fun _ : U => ℝ) j 1) ᵥ* V)) 0 0 := by
    have h2 : HasDerivAt (fun t : ℝ => s + t • Pi.single (M := fun _ : U => ℝ) j 1)
        ((1 : ℝ) • Pi.single (M := fun _ : U => ℝ) j 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add s
    have h3 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])
    rw [one_smul, h0] at h3
    exact h3
  have h3 := hasDerivAt_pi.1 h1 r
  have h4 := hasDerivAt_psi_gts L hid F R W D
    (fun t : ℝ => (s + t • Pi.single (M := fun _ : U => ℝ) j 1) ᵥ* V) (V j) 0 (fun b => ?_) r
  · have h5 := h4.unique h3
    simp only [zero_smul, add_zero] at h5
    exact hr h5
  · have h6 : ∀ i, HasDerivAt (fun t : ℝ => (s + t • Pi.single (M := fun _ : U => ℝ) j 1) i)
        (Pi.single (M := fun _ : U => ℝ) j 1 i) 0 := by
      intro i
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (Pi.single (M := fun _ : U => ℝ) j 1 i)).const_add (s i)
    have h7 := hasDerivAt_vecMul_gts h6 V b
    rwa [Matrix.single_one_vecMul] at h7

/-- Helper: signed permuted outputs of the hidden units, seen as signed permuted rows of the
write. -/
private theorem vecMul_rowS_gts {m n : Type} [Fintype m] (σ : m → ℝ) (p : m ≃ m)
    (X : Matrix m n ℝ) (y : m → ℝ) :
    (fun k => σ (p.symm k) * y (p.symm k)) ᵥ* X = y ᵥ* rowS_gts σ p X := by
  funext a
  simp only [Matrix.vecMul, dotProduct, rowS_gts, Matrix.of_apply]
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply]
  ring

/-- **The induction on the layers:** two networks with the same function that satisfy the generic
conditions differ by one change of basis at each hidden state and by permutations and signs of the
hidden units. The first layer is determined by `exists_equiv_of_tanh_comp_eq`, and the layers after
it are a network whose embedding is the write of the first layer. -/
private theorem core_gts {d dOut : Type} [Fintype d] [DecidableEq d] [Fintype dOut] : ∀ (L : ℕ)
    (hid : Fin L → Type) (F : ∀ ℓ, Fintype (hid ℓ)) (m : Type) (_ : Fintype m)
    (E E' : Matrix m d ℝ) (R R' : ∀ ℓ, Matrix d (hid ℓ) ℝ) (W W' : ∀ ℓ, Matrix (hid ℓ) d ℝ)
    (D D' : Matrix d dOut ℝ),
    (∃ El : Matrix d m ℝ, El * E = 1) → (∀ ℓ, ∃ Rr : Matrix (hid ℓ) d ℝ, R ℓ * Rr = 1) →
    (∀ ℓ, ∃ Wl : Matrix d (hid ℓ) ℝ, Wl * W ℓ = 1) → (∃ Dr : Matrix dOut d ℝ, D * Dr = 1) →
    (∀ ℓ, Indep_gts (E * R ℓ)) → (∀ k ℓ, Indep_gts (W k * R ℓ)) →
    (∀ ℓ, Indep_gts (E' * R' ℓ)) → (∀ k ℓ, Indep_gts (W' k * R' ℓ)) →
    DerivNe_gts L hid F R W D → DerivNe_gts L hid F R' W' D' →
    (∀ x : m → ℝ, psi_gts L hid F R W D (x ᵥ* E) = psi_gts L hid F R' W' D' (x ᵥ* E')) →
    ∃ (G : Fin (L + 1) → GL d ℝ) (p : ∀ ℓ, hid ℓ ≃ hid ℓ) (s : ∀ ℓ, hid ℓ → ℝ),
      (∀ ℓ i, s ℓ i = 1 ∨ s ℓ i = -1) ∧ E' = E * (G 0 : Matrix d d ℝ) ∧
      (∀ ℓ, colS_gts (s ℓ) (p ℓ) (R' ℓ)
        = (((G ℓ.castSucc)⁻¹ : GL d ℝ) : Matrix d d ℝ) * R ℓ) ∧
      (∀ ℓ, rowS_gts (s ℓ) (p ℓ) (W' ℓ) = W ℓ * (G ℓ.succ : Matrix d d ℝ)) ∧
      D' = (((G (Fin.last L))⁻¹ : GL d ℝ) : Matrix d d ℝ) * D
  | 0, hid, F, m, _, E, E', R, R', W, W', D, D', ⟨El, hE⟩, _, _, ⟨Dr, hD⟩, _, _, _, _, _, _, h => by
    -- no layer: the linear functions `x E D` and `x E' D'` agree
    classical
    have h1 : E * D = E' * D' := by
      ext i r
      have h2 := congrFun (h (Pi.single i 1)) r
      simp only [psi_gts, Matrix.single_one_vecMul] at h2
      exact h2
    obtain ⟨G, h2, h3⟩ := factor_gts hE hD h1
    exact ⟨fun _ => G, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, h2,
      fun ℓ => ℓ.elim0, fun ℓ => ℓ.elim0, h3⟩
  | L + 1, hid, F, m, _, E, E', R, R', W, W', D, D', ⟨El, hE⟩, hR, hW, hD, hER, hWR, hER', hWR',
      hN, hN', h => by
    classical
    -- the first layer up to its order and its signs, and free variables for its outputs
    have hcol : ∀ (A : Matrix m d ℝ) (B : Matrix d (hid 0) ℝ) (x : m → ℝ),
        (fun i => Real.tanh (((x ᵥ* A) ᵥ* B) i))
          = fun i => Real.tanh ((fun j => (A * B) j i) ⬝ᵥ x) := by
      intro A B x
      funext i
      rw [Matrix.vecMul_vecMul]
      exact congrArg Real.tanh (dotProduct_comm _ _)
    obtain ⟨p₀, s₀, hs₀, h1, h2⟩ := exists_equiv_of_tanh_comp_eq (I := m) (U := hid 0)
      (U' := hid 0) (hER 0) (hER' 0)
      (K := fun y => psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R ℓ.succ)
        (fun ℓ => W ℓ.succ) D (y ᵥ* W 0))
      (K' := fun y => psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R' ℓ.succ)
        (fun ℓ => W' ℓ.succ) D' (y ᵥ* W' 0))
      ((analytic_after_gts L _ _ _ _ D (W 0)).mono (Set.subset_univ _))
      ((analytic_after_gts L _ _ _ _ D' (W' 0)).mono (Set.subset_univ _))
      (fun s hs j => fderiv_after_ne_gts L _ _ _ _ D (W 0) s j (hN.1 s hs j))
      (fun s hs j => fderiv_after_ne_gts L _ _ _ _ D' (W' 0) s j (hN'.1 s hs j))
      (fun x => by
        have h3 := h x
        rw [psi_gts, psi_gts, hcol, hcol] at h3
        exact h3)
    -- the change of basis at the first hidden state
    have h3 : E * R 0 = E' * colS_gts s₀ p₀ (R' 0) := by
      ext j i
      have h4 := congrFun (h1 i) j
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      rw [mul_colS_gts, h4, ← mul_assoc, sign_mul_self_gts (hs₀ i), one_mul]
    obtain ⟨Rr, hRr⟩ := hR 0
    obtain ⟨G₀, hG1, hG2⟩ := factor_gts hE hRr h3
    -- the layers after the first one have the same function on the cube, so everywhere
    have h4 : (fun y : hid 0 → ℝ => psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ)
          (fun ℓ => R ℓ.succ) (fun ℓ => W ℓ.succ) D (y ᵥ* W 0))
        = fun y => psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R' ℓ.succ)
          (fun ℓ => W' ℓ.succ) D' (y ᵥ* rowS_gts s₀ p₀ (W' 0)) := by
      refine (analytic_after_gts L _ _ _ _ D (W 0)).eq_of_eventuallyEq
        (analytic_after_gts L _ _ _ _ D' (rowS_gts s₀ p₀ (W' 0))) (z₀ := 0) ?_
      have h5 : Set.Icc (-1 : hid 0 → ℝ) 1 ∈ nhds (0 : hid 0 → ℝ) := by
        rw [← Set.pi_univ_Icc]
        exact set_pi_mem_nhds Set.finite_univ fun i _ => Icc_mem_nhds (by simp) (by simp)
      filter_upwards [h5] with y hy
      have h6 := h2 y hy
      rwa [vecMul_rowS_gts] at h6
    obtain ⟨G, p, s, hs, hG3, hG4, hG5, hG6⟩ := core_gts L (fun ℓ => hid ℓ.succ)
      (fun ℓ => F ℓ.succ) (hid 0) (F 0) (W 0) (rowS_gts s₀ p₀ (W' 0)) (fun ℓ => R ℓ.succ)
      (fun ℓ => R' ℓ.succ) (fun ℓ => W ℓ.succ) (fun ℓ => W' ℓ.succ) D D' (hW 0)
      (fun ℓ => hR ℓ.succ) (fun ℓ => hW ℓ.succ) hD (fun ℓ => hWR 0 ℓ.succ)
      (fun k ℓ => hWR k.succ ℓ.succ) (fun ℓ => (hWR' 0 ℓ.succ).rowS hs₀ p₀)
      (fun k ℓ => hWR' k.succ ℓ.succ) hN.2 hN'.2 fun y => congrFun h4 y
    refine ⟨Fin.cons G₀ G, Fin.cons p₀ p, Fin.cons s₀ s, ?_, hG1, ?_, ?_, ?_⟩
    · exact Fin.cases hs₀ hs
    · exact Fin.cases hG2 hG4
    · exact Fin.cases hG3 hG5
    · exact hG6

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Nonempty T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-! ### The conditions hold at almost all weights -/

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dIn] in
/-- Helper: the columns of a product of two analytic families are independent over `ℚ` at almost
all parameters, if for every column there is a parameter where the left factor has the entries `1`
and the right factor has the entries `1` in this column and `0` in the others. The rational
relations are countably many, and each one fails outside the zero set of an analytic function. -/
private theorem ae_indep_gts [Nonempty d] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {m n : Type} [Nonempty m] [Fintype n] (X : P → Matrix m d ℝ)
    (Y : P → Matrix d n ℝ) (hX : ∀ j a, AnalyticOnNhd ℝ (fun p => X p j a) Set.univ)
    (hY : ∀ a i, AnalyticOnNhd ℝ (fun p => Y p a i) Set.univ)
    (h : ∀ i, ∃ p, (∀ j a, X p j a = 1) ∧ (∀ a, Y p a i = 1) ∧ ∀ i', i' ≠ i → ∀ a, Y p a i' = 0) :
    ∀ᵐ p ∂μ, Indep_gts (X p * Y p) := by
  obtain ⟨j⟩ := ‹Nonempty m›
  have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ᵐ p ∂μ, ∀ q : n → ℚ, q ≠ 0 → ∑ i, (q i : ℝ) * (X p * Y p) j i ≠ 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q = 0
    · exact Filter.Eventually.of_forall fun p h => absurd hq h
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      have h2 : AnalyticOnNhd ℝ (fun p => ∑ i, (q i : ℝ) * (X p * Y p) j i) Set.univ := by
        simp only [Matrix.mul_apply]
        exact Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul
          (Finset.analyticOnNhd_fun_sum _ fun a _ => (hX j a).mul (hY a i))
      have h3 : ∃ p, ∑ i, (q i : ℝ) * (X p * Y p) j i ≠ 0 := by
        obtain ⟨p, h4, h5, h6⟩ := h i
        refine ⟨p, ?_⟩
        rw [Finset.sum_eq_single i]
        · have h7 : (X p * Y p) j i = Fintype.card d := by simp [Matrix.mul_apply, h4, h5]
          rw [h7]
          exact mul_ne_zero (Rat.cast_ne_zero.2 hi) hc
        · intro i' _ hi'
          have h7 : (X p * Y p) j i' = 0 := by simp [Matrix.mul_apply, h6 i' hi']
          rw [h7, mul_zero]
        · exact fun h => absurd (Finset.mem_univ i) h
      have h4 := measure_zeroSet_of_analytic μ h2 h3
      have h5 : ∀ᵐ p ∂μ, ∑ i, (q i : ℝ) * (X p * Y p) j i ≠ 0 := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using h4
      filter_upwards [h5] with p h5 _ using h5
  filter_upwards [h1] with p h1
  rw [Indep_gts, Fintype.linearIndependent_iff]
  intro q hq
  by_contra h2
  refine h1 q (fun h3 => h2 fun i => congrFun h3 i) ?_
  have h3 := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Rat.smul_def] using h3

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the derivatives in the outputs of the hidden units at the corners of the cubes are not
zero at almost all parameters of an analytic family of weights, if all weights are positive at one
parameter. -/
private theorem ae_derivNe_gts [Nonempty d] [Nonempty dOut] {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] (p₀ : P) : ∀ (L : ℕ) (hid : Fin L → Type) (F : ∀ ℓ, Fintype (hid ℓ))
    (R : P → ∀ ℓ, Matrix d (hid ℓ) ℝ) (W : P → ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : P → Matrix d dOut ℝ),
    (∀ ℓ, Nonempty (hid ℓ)) → (∀ ℓ b i, AnalyticOnNhd ℝ (fun p => R p ℓ b i) Set.univ) →
    (∀ ℓ i b, AnalyticOnNhd ℝ (fun p => W p ℓ i b) Set.univ) →
    (∀ b r, AnalyticOnNhd ℝ (fun p => D p b r) Set.univ) → (∀ ℓ b i, 0 < R p₀ ℓ b i) →
    (∀ ℓ i b, 0 < W p₀ ℓ i b) → (∀ b r, 0 < D p₀ b r) →
      ∀ᵐ p ∂μ, DerivNe_gts L hid F (R p) (W p) (D p)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => Filter.Eventually.of_forall fun _ => trivial
  | L + 1, hid, F, R, W, D, hne, hR, hW, hD, hR₀, hW₀, hD₀ => by
    obtain ⟨r⟩ := ‹Nonempty dOut›
    -- the layers after the first one
    have h1 := ae_derivNe_gts μ p₀ L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ)
      (fun p ℓ => R p ℓ.succ) (fun p ℓ => W p ℓ.succ) D (fun ℓ => hne ℓ.succ)
      (fun ℓ => hR ℓ.succ) (fun ℓ => hW ℓ.succ) hD (fun ℓ => hR₀ ℓ.succ) (fun ℓ => hW₀ ℓ.succ) hD₀
    -- the first layer: finitely many corners `e` and hidden units `j`
    have h2 : ∀ᵐ p ∂μ, ∀ (e : hid 0 → Bool) (j : hid 0),
        dpsi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ) (fun ℓ => R p ℓ.succ)
          (fun ℓ => W p ℓ.succ) (D p) ((fun i => if e i then (1 : ℝ) else -1) ᵥ* W p 0) (W p 0 j) r
          ≠ 0 := by
      refine ae_all_iff.2 fun e => ae_all_iff.2 fun j => ?_
      have h3 := (analytic_psi_gts L (fun ℓ => hid ℓ.succ) (fun ℓ => F ℓ.succ)
        (fun p ℓ => R p ℓ.succ) (fun p ℓ => W p ℓ.succ) D
        (fun p => (fun i => if e i then (1 : ℝ) else -1) ᵥ* W p 0) (fun p => W p 0 j)
        (fun ℓ => hR ℓ.succ) (fun ℓ => hW ℓ.succ) hD
        (fun b => analytic_vecMul_gts (h := fun _ i => if e i then (1 : ℝ) else -1)
          (fun _ => analyticOnNhd_const) (hW 0) b) (hW 0 j) r).2
      have h4 := measure_zeroSet_of_analytic μ h3 ⟨p₀, (dpsi_pos_gts L _ _ _ _ _ _ _
        (fun ℓ => hne ℓ.succ) (fun ℓ => hR₀ ℓ.succ) (fun ℓ => hW₀ ℓ.succ) hD₀ (hW₀ 0 j) r).ne'⟩
      rw [ae_iff]
      simpa only [ne_eq, not_not] using h4
    filter_upwards [h1, h2] with p h1 h2
    refine ⟨fun s hs j => ⟨r, ?_⟩, h1⟩
    classical
    have h3 : s = fun i => if (decide (s i = 1) : Bool) then (1 : ℝ) else -1 := by
      funext i
      rcases hs i with h | h
      · simp [h]
      · rw [h]
        norm_num
    rw [h3]
    exact h2 (fun i => decide (s i = 1)) j

/-- The generic conditions on the weights: `d` rows or columns of every weight matrix form an
invertible matrix, the columns of the products `E W_read^ℓ` and `W_write^k W_read^ℓ` are
independent over `ℚ`, and the derivatives at the corners are not zero. -/
private def Good_gts (E : Matrix dIn d ℝ) (R : ∀ ℓ, Matrix d (hid ℓ) ℝ)
    (W : ∀ ℓ, Matrix (hid ℓ) d ℝ) (D : Matrix d dOut ℝ) : Prop :=
  ((∀ ℓ, Indep_gts (E * R ℓ)) ∧ (∀ k ℓ, Indep_gts (W k * R ℓ)) ∧
      DerivNe_gts L hid inferInstance R W D) ∧
    (∀ (ℓ : Fin L) (c : d ↪ hid ℓ), IsUnit ((R ℓ).submatrix id c).det) ∧
    (∀ c : d ↪ dOut, IsUnit (D.submatrix id c).det) ∧
    (∀ ρ : d ↪ dIn, IsUnit (E.submatrix ρ id).det) ∧
    (∀ (ℓ : Fin L) (ρ : d ↪ hid ℓ), IsUnit ((W ℓ).submatrix ρ id).det)

omit [Nonempty T] in
/-- Helper: almost all weights satisfy the generic conditions. -/
private theorem ae_good_gts [Nonempty d] [Nonempty dIn] [Nonempty dOut]
    (hne : ∀ ℓ, Nonempty (hid ℓ))
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Good_gts (hid := hid) θ.E θ.read θ.write θ.D := by
  classical
  -- every entry of the weights is a linear function of the weights, so it is analytic
  have hl : ∀ l : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut →ₗ[ℝ] ℝ,
      AnalyticOnNhd ℝ (fun θ => l θ) Set.univ := fun l => by
    rw [show (fun θ => l θ) = ⇑l from rfl, ← LinearMap.coe_toContinuousLinearMap' l]
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  have hE : ∀ j a, AnalyticOnNhd ℝ (fun θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid)
      dIn dOut => θ.E j a) Set.univ := fun j a =>
    hl { toFun := fun θ => θ.E j a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hD : ∀ a r, AnalyticOnNhd ℝ (fun θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid)
      dIn dOut => θ.D a r) Set.univ := fun a r =>
    hl { toFun := fun θ => θ.D a r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hR : ∀ ℓ a i, AnalyticOnNhd ℝ (fun θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid)
      dIn dOut => θ.read ℓ a i) Set.univ := fun ℓ a i =>
    hl { toFun := fun θ => θ.read ℓ a i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hW : ∀ ℓ i a, AnalyticOnNhd ℝ (fun θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid)
      dIn dOut => θ.write ℓ i a) Set.univ := fun ℓ i a =>
    hl { toFun := fun θ => θ.write ℓ i a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- the weights with the entries `1` in `E` and the writes and in one column of the reads
  have hw : ∀ (ℓ : Fin L) (i : hid ℓ), ∃ θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid)
      dIn dOut, (∀ j a, θ.E j a = 1) ∧ (∀ k j a, θ.write k j a = 1) ∧ (∀ a, θ.read ℓ a i = 1) ∧
        ∀ i', i' ≠ i → ∀ a, θ.read ℓ a i' = 0 := by
    intro ℓ i
    refine ⟨⟨fun _ _ => 1, fun k _ i' => if (⟨k, i'⟩ : Σ ℓ, hid ℓ) = ⟨ℓ, i⟩ then 1 else 0,
      fun _ _ _ => 1, 0⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun a => ite_eq_left rfl,
      fun i' hi a => ite_eq_right fun h => hi (sigma_mk_injective h)⟩
  have h1 : ∀ᵐ θ ∂μ, ∀ ℓ, Indep_gts (θ.E * θ.read ℓ) := by
    refine ae_all_iff.2 fun ℓ => ae_indep_gts μ (fun θ => θ.E) (fun θ => θ.read ℓ) hE (hR ℓ) ?_
    intro i
    obtain ⟨θ, h1, -, h3, h4⟩ := hw ℓ i
    exact ⟨θ, h1, h3, h4⟩
  have h2 : ∀ᵐ θ ∂μ, ∀ k ℓ, Indep_gts (θ.write k * θ.read ℓ) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun ℓ => ?_
    have := hne k
    refine ae_indep_gts μ (fun θ => θ.write k) (fun θ => θ.read ℓ) (hW k) (hR ℓ) fun i => ?_
    obtain ⟨θ, -, h2, h3, h4⟩ := hw ℓ i
    exact ⟨θ, h2 k, h3, h4⟩
  have h3 : ∀ᵐ θ ∂μ, DerivNe_gts L hid inferInstance θ.read θ.write θ.D :=
    ae_derivNe_gts μ ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ => 1⟩ L hid _
      (fun θ => θ.read) (fun θ => θ.write) (fun θ => θ.D) hne hR hW hD
      (fun _ _ _ => one_pos) (fun _ _ _ => one_pos) (fun _ _ => one_pos)
  filter_upwards [h1, h2, h3, ae_isUnit_det_submatrix μ] with θ h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the output of the skipless network at the token `t₀`, for an input whose rows are all
`x`. -/
private theorem eval_eq_psi_gts
    (θ : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut) (t₀ : T) (x : dIn → ℝ) :
    eval (Arch.mlp Real.tanh id hid) 0 θ (Matrix.of fun _ => x) t₀
      = psi_gts L hid inferInstance θ.read θ.write θ.D (x ᵥ* θ.E) := by
  have h1 := psi_eq_gts L hid inferInstance θ.read θ.write θ.D
    (fun k => hidden (Arch.mlp Real.tanh id hid) 0 θ (Matrix.of fun _ => x) k t₀) (fun ℓ => by
      rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
      rfl)
  rw [hidden_zero] at h1
  exact h1.symm

/-- **Skipless networks of `tanh` layers without normalization:** the same with one change of basis
`G ℓ` at each hidden state, for layers with at least `d_model` hidden units. -/
theorem ae_global_tanh_skipless (hd : 1 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ))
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
  refine ⟨{θ | Good_gts (hid := hid) θ.E θ.read θ.write θ.D}, ae_good_gts hne μ, ?_⟩
  intro θ hθ θ' hθ' heq
  -- the weights have rank `d`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hdOut
  have hE := exists_left_inverse_gts θ.E ρ (hθ.2.2.2.1 ρ)
  have hD := exists_right_inverse_gts θ.D c (hθ.2.2.1 c)
  have hW : ∀ ℓ, ∃ Wl : Matrix d (hid ℓ) ℝ, Wl * θ.write ℓ = 1 := by
    intro ℓ
    obtain ⟨ρ'⟩ := Function.Embedding.nonempty_of_card_le (hhid ℓ)
    exact exists_left_inverse_gts _ ρ' (hθ.2.2.2.2 ℓ ρ')
  have hR : ∀ ℓ, ∃ Rr : Matrix (hid ℓ) d ℝ, θ.read ℓ * Rr = 1 := by
    intro ℓ
    obtain ⟨c'⟩ := Function.Embedding.nonempty_of_card_le (hhid ℓ)
    exact exists_right_inverse_gts _ c' (hθ.2.1 ℓ c')
  -- the induction on the layers, at the inputs whose rows are all equal
  obtain ⟨G, p, s, hs, h1, h2, h3, h4⟩ := core_gts L hid inferInstance dIn inferInstance θ.E θ'.E
    θ.read θ'.read θ.write θ'.write θ.D θ'.D hE hR hW hD hθ.1.1 hθ.1.2.1 hθ'.1.1 hθ'.1.2.1
    hθ.1.2.2 hθ'.1.2.2 fun x => by rw [← eval_eq_psi_gts θ t₀, ← eval_eq_psi_gts θ' t₀, heq]
  exact ⟨G, p, s, hs, h1, fun ℓ => of_colS_gts (hs ℓ) (p ℓ) (h2 ℓ),
    fun ℓ => of_rowS_gts (hs ℓ) (p ℓ) (h3 ℓ), h4⟩

end Skips
