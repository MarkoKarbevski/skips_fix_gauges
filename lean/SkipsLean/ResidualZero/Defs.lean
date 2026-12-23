import SkipsLean.Residual.DepthGeluRMSZero

/-!
# Residual networks under pre-RMSNorm with `ε = 0`: the directions that are left on the spheres

When the writes of a residual network are small, every block reads the normalized embedded input
`n = N_0(x E)`, and the network computes the skip term plus one wide block
`g(n) = ∑_ℓ f_ℓ(n W_read^ℓ) W_write^ℓ`. For `ε = 0` a direction that does not change the function to
first order is the sum of a direction of the one change of basis `c Q` and of a direction `ψ` of the
reads and writes along which, to first order, every row of `g(n)` moves by a multiple of the same
row of `n`, for every `n` whose rows have the norm `√d`
(`exists_co_of_smallWritesLimitNorm_rmsNorm_zero`).

* `wideDir A θ ψ n`: the derivative of `g(n)` along `ψ`.
* `sphereDirs A θ`: the space of these directions `ψ`.
* `NonzeroOn A X θ`: no hidden state of the residual network at an input of the batch `X` has a zero
  row, so that the network with `ε = 0` is defined on `X`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- The derivative of the wide block `n ↦ ∑_ℓ f_ℓ(n W_read^ℓ) W_write^ℓ` along the reads and the
writes of `ψ`, at the weights `θ`. -/
noncomputable def wideDir (A : Arch T d L) (θ ψ : Params A dIn dOut) (n : Matrix T d ℝ) :
    Matrix T d ℝ :=
  ∑ ℓ, (fderiv ℝ (A.f ℓ) (n * θ.read ℓ) (n * ψ.read ℓ) * θ.write ℓ
    + A.f ℓ (n * θ.read ℓ) * ψ.write ℓ)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The derivative of the wide block is additive in the direction. -/
theorem wideDir_add (A : Arch T d L) (θ ψ ψ' : Params A dIn dOut) (n : Matrix T d ℝ) :
    wideDir A θ (ψ + ψ') n = wideDir A θ ψ n + wideDir A θ ψ' n := by
  rw [wideDir, wideDir, wideDir, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : (ψ + ψ').read ℓ = ψ.read ℓ + ψ'.read ℓ := rfl
  have h2 : (ψ + ψ').write ℓ = ψ.write ℓ + ψ'.write ℓ := rfl
  rw [h1, h2, Matrix.mul_add, map_add, Matrix.add_mul, Matrix.mul_add]
  abel

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The derivative of the wide block is homogeneous in the direction. -/
theorem wideDir_smul (A : Arch T d L) (θ ψ : Params A dIn dOut) (c : ℝ) (n : Matrix T d ℝ) :
    wideDir A θ (c • ψ) n = c • wideDir A θ ψ n := by
  rw [wideDir, wideDir, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : (c • ψ).read ℓ = c • ψ.read ℓ := rfl
  have h2 : (c • ψ).write ℓ = c • ψ.write ℓ := rfl
  rw [h1, h2, Matrix.mul_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-- **The directions that are left on the spheres:** the directions `ψ` of the reads and the writes
along which every row of the wide block at `n` moves by a multiple of the same row of `n`, for every
`n` whose rows have the squared norm `d`. -/
def sphereDirs (A : Arch T d L) (θ : Params A dIn dOut) : Submodule ℝ (Params A dIn dOut) where
  carrier := {ψ | ψ.E = 0 ∧ ψ.D = 0 ∧ ∀ n : Matrix T d ℝ, (∀ t, n t ⬝ᵥ n t = Fintype.card d) →
    ∀ t, ∃ m : ℝ, wideDir A θ ψ n t = m • n t}
  add_mem' := by
    rintro ψ ψ' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, fun n hn t => ?_⟩
    · show ψ.E + ψ'.E = 0
      rw [h1, h1', add_zero]
    · show ψ.D + ψ'.D = 0
      rw [h2, h2', add_zero]
    · obtain ⟨m, hm⟩ := h3 n hn t
      obtain ⟨m', hm'⟩ := h3' n hn t
      refine ⟨m + m', ?_⟩
      rw [wideDir_add, add_smul, ← hm, ← hm']
      rfl
  zero_mem' := by
    refine ⟨rfl, rfl, fun n _ t => ⟨0, ?_⟩⟩
    have h := wideDir_smul A θ 0 0 n
    rw [zero_smul, zero_smul] at h
    rw [h, zero_smul]
    rfl
  smul_mem' := by
    rintro c ψ ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, fun n hn t => ?_⟩
    · show c • ψ.E = 0
      rw [h1, smul_zero]
    · show c • ψ.D = 0
      rw [h2, smul_zero]
    · obtain ⟨m, hm⟩ := h3 n hn t
      refine ⟨c * m, ?_⟩
      rw [wideDir_smul, mul_smul, ← hm]
      rfl

/-- No hidden state of the residual network with the weights `θ` has a zero row at an input of the
batch `X`. -/
def NonzeroOn (A : Arch T d L) [DecidableEq d] {n : ℕ} (X : Fin n → Matrix T dIn ℝ)
    (θ : Params A dIn dOut) : Prop :=
  ∀ (i : Fin n) (j : Fin (L + 1)) (t : T), hidden A 1 θ (X i) j t ≠ 0

end Skips
