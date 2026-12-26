import HyperLatent.Sinkhorn.Iterate
import HyperLatent.Sinkhorn.TrivialLogits
import HyperLatent.Manifold.FirstOrder

/-!
# The mixing maps of mHC as deployed

Paper, Appendix D.2. The deployed models compute the mixing matrix with the first `K` steps of the
Sinkhorn iteration, not with its limit `𝒮`. The proof of the count needs only a few properties of
the map from the logits to the mixing matrix, which both maps have (`MixMap`): it is analytic, its
entries are positive, its rows add up to one, and it does not see a space of logits, the kernel of
the projection `center`.

* `exactMix n`: the map `𝒮`, which does not see the `2n - 1` dimensions of `𝒦`.
* `stepMix n K`: the first `K + 1` steps, which do not see the `n` dimensions of the matrices
  `𝟏 μ'^⊤`. (So there is at least one step.)
* `tailRow A c p`: the row `c A_L ⋯ A_{p+1}`, through which the row `c` at the end reads the hidden
  state `p`.
* `MixMap.Detects M C εg φ`: with the matrices `φ = (φ̄^res_ℓ)_ℓ` the mixing sees all logits but
  those of the kernel of `center`, through the rows `c A_L ⋯ A_{ℓ+1}` with `c ∈ C`.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-- **A mixing map:** what the count for mHC uses of the map from the logits to the mixing
matrix. -/
structure MixMap (n : ℕ) where
  /-- The mixing matrix `S(Ω)` of a matrix `Ω` of logits. -/
  S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- The projection of the logits along those that `S` does not see. -/
  center : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ
  /-- The number of the redundant logits. -/
  red : ℕ
  analytic : AnalyticOnNhd ℝ S Set.univ
  pos : ∀ Ω i j, 0 < S Ω i j
  sum_row : ∀ Ω i, ∑ j, S Ω i j = 1
  center_center : ∀ X, center (center X) = center X
  map_add : ∀ Ω X, center X = 0 → S (Ω + X) = S Ω
  finrank_ker : Module.finrank ℝ (LinearMap.ker center) = red

/-- **The doubly stochastic map `𝒮`.** -/
noncomputable def exactMix (n : ℕ) : MixMap n where
  S := sinkhorn
  center := centerLogits n
  red := 2 * n - 1
  analytic := analyticOnNhd_sinkhorn
  pos := sinkhorn_pos
  sum_row Ω i := sum_row_of_mem_doublyStochastic (isScaling_sinkhorn Ω).mem i
  center_center := centerLogits_centerLogits
  map_add Ω X hX := by
    refine ((sinkhorn_eq_sinkhorn_iff Ω (Ω + X)).2 ?_).symm
    rw [add_sub_cancel_left]
    exact centerLogits_eq_zero_iff.1 hX
  finrank_ker := by
    have h : LinearMap.ker (centerLogits n) = trivialLogits n :=
      Submodule.ext fun _ => LinearMap.mem_ker.trans centerLogits_eq_zero_iff
    rw [h, finrank_trivialLogits]

/-- **The first `K + 1` steps of the Sinkhorn iteration.** -/
noncomputable def stepMix (n K : ℕ) : MixMap n where
  S := sinkhornIter (K + 1)
  center := centerCols n
  red := n
  analytic := analyticOnNhd_sinkhornIter (K + 1)
  pos := sinkhornIter_pos (K + 1)
  sum_row := sum_row_sinkhornIter (Nat.le_add_left 1 K)
  center_center := centerCols_centerCols
  map_add Ω _ hX := sinkhornIter_add (Nat.le_add_left 1 K) Ω (centerCols_eq_zero_iff.1 hX)
  finrank_ker := by
    have h : LinearMap.ker (centerCols n) = columnLogits n :=
      Submodule.ext fun _ => LinearMap.mem_ker.trans centerCols_eq_zero_iff
    rw [h, finrank_columnLogits]

variable {d : Type} [Fintype d] {n L : ℕ}

/-- **The row `c A_L ⋯ A_{p+1}`,** for the mixing matrices `A` of the layers and a row `c` that
reads the streams at the end: the state `p` is read through it. -/
def tailRow (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : Fin (L + 1) → Fin n → ℝ :=
  Fin.reverseInduction c fun k s => s ᵥ* A k

/-- After the last layer the row is `c`. -/
@[simp] theorem tailRow_last (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    tailRow A c (Fin.last L) = c := by
  simp only [tailRow, Fin.reverseInduction_last]

/-- One layer earlier the row is multiplied by its mixing matrix. -/
theorem tailRow_castSucc (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (k : Fin L) :
    tailRow A c k.castSucc = tailRow A c k.succ ᵥ* A k := by
  simp only [tailRow, Fin.reverseInduction_castSucc]

/-- The logits `mat(r̂ φ̄)` of a token whose streams are all equal to the row `r`, with
`r̂ = r / √(‖r‖²/d + ε)`. -/
noncomputable def rowLogits (ε : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ) (r : d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i m => (Skips.rmsRow ε r ᵥ* φ) (i, m)

/-- The logits of a token depend on its row only. -/
theorem mixLogits_apply_row {T : Type} (ε : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ) (u : Matrix T d ℝ)
    (t : T) : mixLogits ε φ u t = rowLogits ε φ (u t) := rfl

/-- **The mixing sees all logits but the redundant ones,** at the matrices `φ = (φ̄^res_ℓ)_ℓ` and
through the rows `s = c A_L ⋯ A_{ℓ+1}` with `c ∈ C`, where all mixing matrices belong to a token
with the row `r` in all streams. In every layer but the first one:
* `linear`: if `s DS(Ω_ℓ)[mat(r̂ φ') + X₀] = 0` for all rows `r`, the rows of `φ'` and `X₀` are
  redundant;
* `quadratic`: if `s DS(Ω_ℓ)[∑_i b_i X_i] b = 0` for all `r` and all columns `b`, all `X_i` are
  redundant. -/
structure MixMap.Detects (M : MixMap n) (C : Set (Fin n → ℝ)) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) : Prop where
  linear : ∀ ℓ : Fin L, 0 < (ℓ : ℕ) → ∀ (φ' : Matrix d (Fin n × Fin n) ℝ)
    (X₀ : Matrix (Fin n) (Fin n) ℝ),
    (∀ r : d → ℝ, ∀ c ∈ C, tailRow (fun j => M.S (rowLogits (εg j) (φ j) r)) c ℓ.succ
      ᵥ* fderiv ℝ M.S (rowLogits (εg ℓ) (φ ℓ) r) (rowLogits (εg ℓ) φ' r + X₀) = 0) →
    (∀ j, M.center (logitRow φ' j) = 0) ∧ M.center X₀ = 0
  quadratic : ∀ ℓ : Fin L, 0 < (ℓ : ℕ) → ∀ X : Fin n → Matrix (Fin n) (Fin n) ℝ,
    (∀ r : d → ℝ, ∀ c ∈ C, ∀ b : Fin n → ℝ,
      tailRow (fun j => M.S (rowLogits (εg j) (φ j) r)) c ℓ.succ
        ⬝ᵥ (fderiv ℝ M.S (rowLogits (εg ℓ) (φ ℓ) r) (∑ i, b i • X i) *ᵥ b) = 0) →
    ∀ i, M.center (X i) = 0

end HyperLatent
