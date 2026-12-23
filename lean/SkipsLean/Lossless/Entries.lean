import SkipsLean.Dimension.ParameterCount

/-!
# The entries of the weights

Paper (extended abstract): a lossless parameter reduction fixes entries of the weights
`θ = (E, W_read^1, W_write^1, …, D)`, and pruning sets entries to zero. Here the entries of all
matrices of `θ` get one index type, `Params.Entry`, and `θ` is the same as the function that gives
the number at every entry. There are `P` entries.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ}

namespace Params

/-- The places of the entries of the weights: the entries of `E`, of the reads, of the writes, and
of `D`. -/
abbrev Entry (A : Arch T d L) (dIn dOut : Type*) : Type _ :=
  (dIn × d) ⊕ ((Σ ℓ, d × A.r ℓ) ⊕ ((Σ ℓ, A.w ℓ × d) ⊕ (d × dOut)))

variable {A : Arch T d L}

/-- The number at an entry of the weights. -/
def entry (θ : Params A dIn dOut) : Entry A dIn dOut → ℝ
  | .inl e => θ.E e.1 e.2
  | .inr (.inl e) => θ.read e.1 e.2.1 e.2.2
  | .inr (.inr (.inl e)) => θ.write e.1 e.2.1 e.2.2
  | .inr (.inr (.inr e)) => θ.D e.1 e.2

/-- The weights are the same as the numbers at their entries. -/
def entryEquiv : Params A dIn dOut ≃ₗ[ℝ] (Entry A dIn dOut → ℝ) where
  toFun := entry
  invFun v := ⟨fun i j => v (.inl (i, j)), fun ℓ i j => v (.inr (.inl ⟨ℓ, i, j⟩)),
    fun ℓ i j => v (.inr (.inr (.inl ⟨ℓ, i, j⟩))), fun i j => v (.inr (.inr (.inr (i, j))))⟩
  left_inv _ := rfl
  right_inv v := by
    funext e
    rcases e with e | e | e | e <;> rfl
  map_add' θ η := by
    funext e
    rcases e with e | e | e | e <;> rfl
  map_smul' c θ := by
    funext e
    rcases e with e | e | e | e <;> rfl

@[simp] theorem entryEquiv_apply (θ : Params A dIn dOut) : entryEquiv θ = θ.entry := rfl

@[simp] theorem entry_entryEquiv_symm (v : Entry A dIn dOut → ℝ) :
    (entryEquiv.symm v).entry = v := entryEquiv.apply_symm_apply v

/-- There are `P` entries. -/
theorem card_entry [Fintype d] [Fintype dIn] [Fintype dOut] :
    Fintype.card (Entry A dIn dOut) = Module.finrank ℝ (Params A dIn dOut) := by
  rw [(entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

end Params

end Skips
