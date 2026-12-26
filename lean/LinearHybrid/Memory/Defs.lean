import SkipsLean.Imports

/-!
# The memory of a linear attention head

Paper, Section 3, equation (2): a head carries a matrix from token to token, its *memory*,

  `S_t = A_t S_{t-1} + β_t k_tᵀ u_t`,   `o_t = q_t S_t`,   `S_0 = 0`.

The tokens are numbered from `0` here, so `memory A B (t + 1)` is the memory after token `t`, and
`memory A B 0 = 0`. `B_t` is what token `t` writes, `β_t k_tᵀ u_t` in equation (2).
-/

namespace LinearHybrid

open Matrix

variable {n : ℕ} {K V : Type*} [Fintype K]

/-- **The memory,** equation (2): `memory A B (t + 1) = A_t (memory A B t) + B_t`, starting at `0`.
After the last token it stays as it is. -/
def memory (A : Fin n → Matrix K K ℝ) (B : Fin n → Matrix K V ℝ) : ℕ → Matrix K V ℝ
  | 0 => 0
  | t + 1 => if h : t < n then A ⟨t, h⟩ * memory A B t + B ⟨t, h⟩ else memory A B t

/-- **What token `t` writes** in equation (2): the matrix `β_t k_tᵀ u_t`. -/
def writes (β : Fin n → ℝ) (k : Fin n → K → ℝ) (u : Fin n → V → ℝ) (t : Fin n) : Matrix K V ℝ :=
  β t • vecMulVec (k t) (u t)

/-- **The outputs of a head,** equation (2): `o_t = q_t S_t`. -/
def readout (A : Fin n → Matrix K K ℝ) (β : Fin n → ℝ) (q k : Fin n → K → ℝ) (u : Fin n → V → ℝ)
    (t : Fin n) : V → ℝ :=
  q t ᵥ* memory A (writes β k u) (t + 1)

variable (A : Fin n → Matrix K K ℝ) (B : Fin n → Matrix K V ℝ)

@[simp]
theorem memory_zero : memory A B 0 = 0 := rfl

/-- The recursion of the memory at a token. -/
theorem memory_succ (t : Fin n) : memory A B (t + 1) = A t * memory A B t + B t := by
  rw [memory, dite_eq_left t.2]

/-- As long as nothing is written, the memory is zero. -/
theorem memory_eq_zero {m : ℕ} (h : ∀ s : Fin n, (s : ℕ) < m → B s = 0) : memory A B m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 := ih fun s hs => h s (hs.trans m.lt_succ_self)
    rw [memory]
    split_ifs with hm
    · rw [h0, Matrix.mul_zero, zero_add, h ⟨m, hm⟩ m.lt_succ_self]
    · exact h0

/-- If only token `t` has written something, the memory after token `t` is what it wrote. -/
theorem memory_succ_of_first (t : Fin n) (h : ∀ s : Fin n, s < t → B s = 0) :
    memory A B (t + 1) = B t := by
  rw [memory_succ, memory_eq_zero A B fun s hs => h s hs, Matrix.mul_zero, zero_add]

end LinearHybrid
