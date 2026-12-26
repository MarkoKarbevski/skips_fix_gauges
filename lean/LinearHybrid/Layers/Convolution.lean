import LinearHybrid.General.Functions
import Mathlib.Tactic.DeriveFintype

/-!
# The short convolution

Paper, Section 4: "The *short convolution* mixes every channel with its values at the last `c` tokens,
`(κ * z)_t = κ_0 ⊙ z_t + … + κ_{c-1} ⊙ z_{t-c+1}`, where `⊙` multiplies entries. We call the trained
rows `κ_0, …, κ_{c-1}` its *taps*." Appendix A: "In a convolution, `z_t = 0` for `t < 1`."

The channels with a convolution are the columns of `W_Q`, `W_K` and `W_V` (`Chan`). Their number is
`n_c` in the paper: `2 |G| d_k + |H| d_v`, if the heads `H` form the groups `G` that share their
queries and keys.
-/

namespace LinearHybrid

/-- **The channels of the queries, keys and values** of the heads `H`, where the groups `G` of heads
share their queries and keys: the columns of `W_Q`, `W_K` and `W_V`. -/
inductive Chan (G H K V : Type)
  | q (g : G) (l : K)
  | k (g : G) (l : K)
  | v (h : H) (j : V)
  deriving DecidableEq, Fintype

/-- **The number of channels,** `n_c` in the paper. -/
theorem card_chan (G H K V : Type) [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
    [DecidableEq H] [DecidableEq K] [DecidableEq V] : Fintype.card (Chan G H K V)
      = 2 * (Fintype.card G * Fintype.card K) + Fintype.card H * Fintype.card V := by
  let e : Chan G H K V ≃ (G × K) ⊕ (G × K) ⊕ (H × V) :=
    { toFun := fun
        | .q g l => .inl (g, l)
        | .k g l => .inr (.inl (g, l))
        | .v h j => .inr (.inr (h, j))
      invFun := fun
        | .inl x => .q x.1 x.2
        | .inr (.inl x) => .k x.1 x.2
        | .inr (.inr x) => .v x.1 x.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with x | x | x <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- **The short convolution** of the rows `z_0, …, z_{n-1}` with the taps `κ_0, …, κ_{c-1}`:
`(κ * z)_t = ∑_{i < c, i ≤ t} κ_i ⊙ z_{t-i}`. -/
def conv {n c : ℕ} {C : Type*} (κ : Matrix (Fin c) C ℝ) (z : Matrix (Fin n) C ℝ) :
    Matrix (Fin n) C ℝ := Matrix.of fun t j =>
  ∑ i : Fin c, if (i : ℕ) ≤ t then κ i j * z ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ j else 0

end LinearHybrid
