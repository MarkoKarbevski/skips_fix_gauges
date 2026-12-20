import SkipsLean.Depth.Cones

/-!
# MLP blocks with their hidden units frozen, without normalization

Note of 21 December 2026 ("GELU networks: the two cases left open"), Section 2.1: "Let `𝓑°_{>k}`
be the network after `h_k` with all gates frozen, at the active sets of `θ‡` also when the weights
move: `𝓑°_{>L}(h) = h D` and `𝓑°_{>k−1}(h) = 𝓑°_{>k}(g°_k(h))`, where
`g°_k(n) = ∑_{j ≤ d_model} (n c_j) a_j` with the columns and rows of the current weights. It is a
linear map of `h` and a polynomial in the weights; […]" And: "On the frozen ray from `h_k = t ξ` the
input of block `ℓ > k` is `t λ^{ℓ−k−1} ξ`", at `θ‡`; in general it is the image of `ξ` under the
frozen blocks between.

Defined here: the network of MLP blocks in which the hidden units of the active sets `A ℓ` are
linear and the others are removed (`Arch.frozenMlp`), the weights of an MLP network as weights of
it (`Params.toFrozenMlp`), and the frozen ray (`frozenFrom`): the rows that the blocks after `h_k`
read along the frozen network, from the row `ξ` at `h_k`. A frozen block is `frozenMlp` of
`Depth/Cones.lean` on every row (`frozenMlp_block_apply`).
-/

namespace Skips

open Matrix

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} {hid : Fin L → Type}
  [∀ ℓ, Fintype (hid ℓ)]

/-- **The network of MLP blocks with its hidden units frozen** on the active sets `A`, without
normalization: the fixed map of block `ℓ` keeps the pre-activation of a hidden unit of `A ℓ` and
sends the pre-activations of the other hidden units to `0`. -/
noncomputable abbrev Arch.frozenMlp (A : ∀ ℓ, Finset (hid ℓ)) : Arch T d L where
  r := hid
  w := hid
  f ℓ M := Matrix.of fun t => Set.indicator (↑(A ℓ) : Set (hid ℓ)) fun i => M t i
  χ := id

/-- The weights of a network of MLP blocks, as weights of the frozen network: the same
matrices. -/
def Params.toFrozenMlp (A : ∀ ℓ, Finset (hid ℓ))
    (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut) :
    Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut where
  E := θ.E
  read := θ.read
  write := θ.write
  D := θ.D

/-- **The frozen ray.** From the row `ξ` at the hidden state `h_k`: `frozenFrom θ A k ξ j = ξ` for
`j ≤ k`, and `frozenFrom θ A k ξ (ℓ + 1) = g°_ℓ(frozenFrom θ A k ξ ℓ)` (`frozenMlp`) for `k ≤ ℓ`.
So `frozenFrom θ A k ξ ℓ` is the row that block `ℓ` (reading `h_ℓ`) reads along the frozen
network after `h_k`. -/
noncomputable def frozenFrom (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)
    (A : ∀ ℓ, Finset (hid ℓ)) (k : Fin (L + 1)) (ξ : d → ℝ) (j : Fin (L + 1)) : d → ℝ :=
  Fin.induction (motive := fun _ => d → ℝ) ξ
    (fun ℓ v => if k ≤ ℓ.castSucc then frozenMlp θ ℓ (A ℓ) v else ξ) j

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The frozen ray at `h_0` is `ξ`. -/
theorem frozenFrom_zero (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)
    (A : ∀ ℓ, Finset (hid ℓ)) (k : Fin (L + 1)) (ξ : d → ℝ) :
    frozenFrom θ A k ξ 0 = ξ := by
  simp only [frozenFrom, Fin.induction_zero]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- One step of the frozen ray: after `h_k` it applies the frozen block, before it it stays at
`ξ`. -/
theorem frozenFrom_succ (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)
    (A : ∀ ℓ, Finset (hid ℓ)) (k : Fin (L + 1)) (ξ : d → ℝ) (ℓ : Fin L) :
    frozenFrom θ A k ξ ℓ.succ
      = if k ≤ ℓ.castSucc then frozenMlp θ ℓ (A ℓ) (frozenFrom θ A k ξ ℓ.castSucc) else ξ := by
  simp only [frozenFrom, Fin.induction_succ]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The frozen ray from `h_k` starts at `ξ`: `frozenFrom θ A k ξ k = ξ`. -/
theorem frozenFrom_self (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)
    (A : ∀ ℓ, Finset (hid ℓ)) (k : Fin (L + 1)) (ξ : d → ℝ) :
    frozenFrom θ A k ξ k = ξ := by
  induction k using Fin.cases with
  | zero => exact frozenFrom_zero θ A 0 ξ
  | succ ℓ =>
    have h : ¬ (ℓ.succ ≤ ℓ.castSucc) := not_le.2 Fin.castSucc_lt_succ
    rw [frozenFrom_succ]
    simp only [h, ↓reduceIte]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The frozen block, on every row, is `g°_ℓ` (`frozenMlp`). -/
theorem frozenMlp_block_apply (A : ∀ ℓ, Finset (hid ℓ))
    (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut) (ℓ : Fin L) (n : Matrix T d ℝ)
    (t : T) :
    ((Arch.frozenMlp (T := T) (d := d) A).f ℓ (n * θ.read ℓ) * θ.write ℓ) t
      = frozenMlp θ ℓ (A ℓ) (n t) := by
  funext k
  -- entry `k` of row `t`: a sum over the hidden units, in which only those of `A ℓ` count
  change ((Matrix.of fun t => Set.indicator (↑(A ℓ) : Set (hid ℓ))
      fun i => (n * θ.read ℓ) t i) * θ.write ℓ) t k = _
  rw [Matrix.mul_apply, frozenMlp, Finset.sum_apply,
    ← Finset.sum_indicator_subset _ (Finset.subset_univ (A ℓ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply]
  by_cases hi : i ∈ A ℓ
  · -- an active unit: `(n_t c_i) a_i`
    rw [Set.indicator_of_mem (Finset.mem_coe.2 hi), Set.indicator_of_mem (Finset.mem_coe.2 hi)]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, dotProduct, Matrix.transpose_apply]
  · -- an inactive unit contributes `0`
    rw [Set.indicator_of_notMem (Finset.mem_coe.not.2 hi),
      Set.indicator_of_notMem (Finset.mem_coe.not.2 hi), zero_mul]

end Skips
