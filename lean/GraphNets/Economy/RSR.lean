import GraphNets.General.Graphs

/-!
# Theorem 2 for RSR

Paper, Appendix C: "For stocks `i` and `j` with states `s_i, s_j` and `43` numbers `ρ_ij` for their
relations the code computes `ω_ij = φ(s_i h + h₀) + φ(s_j t + t₀) + φ(ρ_ij w + w₀)`,
`σ_ij = exp ω_ij / ∑_{i'} exp ω_{i'j}`, where `i'` runs over the stocks that are related to `j`, and
then the score `φ([s_i, ∑_j σ_ij s_j] o + o₀)`. The term with `t` and `t₀` depends only on `j`, so
it cancels. These are `65` numbers, and nothing else uses them."

* `rsr`: the part of the network that works on the graph.
* `funDim_rsr`: for **all** weights at least `u + 1` parameters are redundant, for states with `u`
  numbers.
* `rsr_numbers`: `65` of `303` for the sizes of the public code.
-/

namespace GraphNets

open Matrix

variable {u ρ : Type} [Fintype u] [Fintype ρ]

/-- **An input of RSR:** the states of `n` stocks, the numbers for the relation of every pair, the
stocks `related j` that are related to stock `j`, and the stock whose score is asked for. -/
structure StockGraph (u ρ : Type) where
  n : ℕ
  state : Fin n → u → ℝ
  relation : Fin n → Fin n → ρ → ℝ
  related : Fin n → Finset (Fin n)
  stock : Fin n

/-- The parameters `((h, h₀), (t, t₀), (w, w₀), (o, o₀))`. -/
abbrev RsrParams (u ρ : Type) : Type :=
  ((u → ℝ) × ℝ) × ((u → ℝ) × ℝ) × ((ρ → ℝ) × ℝ) × ((u ⊕ u → ℝ) × ℝ)

/-- **The part of RSR that works on the graph,** the score of a stock. -/
noncomputable def rsr : RsrParams u ρ → StockGraph u ρ → ℝ
  | ((h, h₀), (t, t₀), (w, w₀), (o, o₀)), G =>
    let ω : Fin G.n → Fin G.n → ℝ := fun i j =>
      leakyRelu (1 / 5) (G.state i ⬝ᵥ h + h₀) + leakyRelu (1 / 5) (G.state j ⬝ᵥ t + t₀)
        + leakyRelu (1 / 5) (G.relation i j ⬝ᵥ w + w₀)
    let σ : Fin G.n → Fin G.n → ℝ := fun i j =>
      if i ∈ G.related j then Real.exp (ω i j) / ∑ i' ∈ G.related j, Real.exp (ω i' j) else 0
    leakyRelu (1 / 5) (Sum.elim (G.state G.stock) (∑ j, σ G.stock j • G.state j) ⬝ᵥ o + o₀)

/-- The term with `t` and `t₀` cancels in the softmax, so they do not change the output. -/
private theorem rsr_congr (h q q' : (u → ℝ) × ℝ) (p : ((ρ → ℝ) × ℝ) × ((u ⊕ u → ℝ) × ℝ))
    (G : StockGraph u ρ) : rsr (h, q, p) G = rsr (h, q', p) G := by
  have e : ∀ (a b c : ℝ), Real.exp (a + b + c) = Real.exp b * Real.exp (a + c) := fun a b c => by
    rw [← Real.exp_add]
    ring_nf
  simp only [rsr, e, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- **Theorem 2 for RSR:** for all weights the `u + 1` parameters `t` and `t₀` are redundant. -/
theorem funDim_rsr (θ : RsrParams u ρ) :
    funDim rsr θ + (Fintype.card u + 1) ≤ Module.finrank ℝ (RsrParams u ρ) := by
  -- a change of `t` and `t₀`
  let T : ((u → ℝ) × ℝ) →ₗ[ℝ] RsrParams u ρ := LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _
  have h := funDim_add_le_of_injective (F := rsr) (θ := θ) T
    (LinearMap.inr_injective.comp LinearMap.inl_injective) fun v =>
      mem_invisible_of_line fun t G => ?_
  · simpa using h
  · obtain ⟨h, q, p⟩ := θ
    simpa [T] using rsr_congr h (q + t • v) q p G

/-- With the sizes of the public code, `303` parameters, of which at least `65` are redundant. -/
theorem rsr_numbers (θ : RsrParams (Fin 64) (Fin 43)) :
    Module.finrank ℝ (RsrParams (Fin 64) (Fin 43)) = 303 ∧ 65 ≤ redundant rsr θ := by
  have h := funDim_rsr θ
  have h1 : Module.finrank ℝ (RsrParams (Fin 64) (Fin 43)) = 303 := by simp
  rw [Fintype.card_fin] at h
  refine ⟨h1, ?_⟩
  rw [redundant]
  omega

end GraphNets
