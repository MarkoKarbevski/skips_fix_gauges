import LinearHybrid.General.Functions

/-!
# Gains behind a normalization (Lemma 8)

Paper, Appendix B.4, **Lemma 8** (Gains). "Let `q(x) = γ^Q ⊙ N(x W_Q)` and `k(x) = γ^K ⊙ N(x W_K)` for
rows `x ∈ ℝ^{1×d}`, where `W_Q` and `W_K` have independent columns. For almost all gains the following
holds. If a direction moves `k(x)` by `k(x) M` and `q(x)` by `q(x)(τ I - Mᵀ)` for all `x`, with a
matrix `M` and a number `τ`, then `Ẇ_Q = 0`, `Ẇ_K = 0`, `M` is diagonal, `γ̇^K = γ^K M` and
`γ̇^Q = γ^Q (τ I - M)`."

The gains for which it holds are those without zeros for which the squares of the products
`γ^K_j γ^Q_j` are different.
-/

namespace LinearHybrid

open Matrix

variable {d K : Type*} [Fintype d] [Fintype K] [DecidableEq K]

/-- A row of queries or keys with an RMSNorm and gains: `γ ⊙ N(x W)`. -/
noncomputable def gainRow (ε : ℝ) (γ : K → ℝ) (W : Matrix d K ℝ) (x : d → ℝ) : K → ℝ :=
  fun l => γ l * Skips.rmsRow ε (x ᵥ* W) l

/-- **Lemma 8 (Gains).** The rows `x W` take all values because the columns of `W` are independent. A
direction `(Ẇ_Q, Ẇ_K, γ̇^Q, γ̇^K)` moves the queries and keys by the derivatives at `s = 0` along the
line of weights through the given ones. -/
theorem gains {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {WQ WK : Matrix d K ℝ}
    (hWQ : Function.Surjective fun x : d → ℝ => x ᵥ* WQ)
    (hWK : Function.Surjective fun x : d → ℝ => x ᵥ* WK) {γQ γK : K → ℝ} (hγQ : ∀ l, γQ l ≠ 0)
    (hγK : ∀ l, γK l ≠ 0) (hγ : ∀ l j, l ≠ j → (γK l * γQ l) ^ 2 ≠ (γK j * γQ j) ^ 2)
    {WQ' WK' : Matrix d K ℝ} {γQ' γK' : K → ℝ} {M : Matrix K K ℝ} {τ : ℝ}
    (hk : ∀ x, HasDerivAt (fun s : ℝ => gainRow εk (γK + s • γK') (WK + s • WK') x)
      (gainRow εk γK WK x ᵥ* M) 0)
    (hq : ∀ x, HasDerivAt (fun s : ℝ => gainRow εq (γQ + s • γQ') (WQ + s • WQ') x)
      (gainRow εq γQ WQ x ᵥ* (τ • (1 : Matrix K K ℝ) - Mᵀ)) 0) :
    WQ' = 0 ∧ WK' = 0 ∧ ∃ μ : K → ℝ, M = diagonal μ ∧ (∀ l, γK' l = γK l * μ l) ∧
      ∀ l, γQ' l = γQ l * (τ - μ l) := by
  sorry

end LinearHybrid
