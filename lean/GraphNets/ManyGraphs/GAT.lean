import GraphNets.General.Graphs

/-!
# Theorem 1 for GAT

Paper, Appendix A: "A head reads the states `s_w` and computes `y_v = s_v W`, `∑_w α_vw y_w + b`,
`α_vw ∝ exp(LeakyReLU(y_v l + λ + y_w r + μ))`, where `w` runs over `v` and its neighbors, and
`∑_w α_vw = 1`. The first layer has `H` heads with `d` numbers. So has the second, and each of these
heads also adds `s_v U + u`. Both layers end with ELU. The last layer takes the mean of `H'` heads
with `C` numbers, and a sigmoid."

* `gatHead`, `gat`: a head and the network.
* `funDim_gat`: for **all** weights at least `2 H + H' + H d + (H' - 1) C` parameters are redundant.
* `gat_proteins`: the numbers for the protein graphs, `1,643` of `2,901,150`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix

variable {φ a d H H' κ : Type} [Fintype φ] [Fintype a] [Fintype d] [Fintype H] [Fintype H']
  [Fintype κ]

/-- The parameters `(W, l, λ, r, μ)` of a head that reads `a` numbers and writes `d`. -/
abbrev HeadParams (a d : Type) : Type := (a → d → ℝ) × (d → ℝ) × ℝ × (d → ℝ) × ℝ

/-- **An attention head of GAT** without its bias `b`, for the node `v`. -/
noncomputable def gatHead : HeadParams a d → (G : Graph φ) → (Fin G.n → a → ℝ) → Fin G.n → d → ℝ
  | (W, l, lam, r, mu), G, s, v =>
    let y : Fin G.n → d → ℝ := fun w => s w ᵥ* of W
    let e : Fin G.n → ℝ := fun w =>
      Real.exp (leakyRelu (1 / 5) ((y v ⬝ᵥ l + lam) + (y w ⬝ᵥ r + mu)))
    let N := insert v (G.neighbors v)
    ∑ w ∈ N, (e w / ∑ w' ∈ N, e w') • y w

/-- The parameters of GAT: the heads and biases `b` of the first layer, the heads, the biases `b`
and the skip `U`, `u` of the second, and the heads and biases of the last one. -/
abbrev GatParams (φ d H H' κ : Type) : Type :=
  ((H → HeadParams φ d) × (H → d → ℝ)) ×
  ((H → HeadParams (H × d) d) × (H → d → ℝ) × (H × d → H × d → ℝ) × (H × d → ℝ)) ×
  ((H' → HeadParams (H × d) κ) × (H' → κ → ℝ))

/-- **GAT** with three layers, for graphs of proteins. -/
noncomputable def gat : GatParams φ d H H' κ → NodeInput φ → κ → ℝ
  | ((h₁, b₁), (h₂, b₂, U, u), (h₃, b₃)), G =>
    let s₁ : Fin G.n → H × d → ℝ := fun v i =>
      elu (gatHead (h₁ i.1) G.toGraph G.x v i.2 + b₁ i.1 i.2)
    let s₂ : Fin G.n → H × d → ℝ := fun v i =>
      elu ((gatHead (h₂ i.1) G.toGraph s₁ v i.2 + b₂ i.1 i.2) + ((s₁ v ᵥ* of U) i + u i))
    fun k => Real.sigmoid
      ((Fintype.card H' : ℝ)⁻¹ * ∑ j, (gatHead (h₃ j) G.toGraph s₂ G.node k + b₃ j k))

/-! ### The moves -/

/-- The velocity of the move that adds a number to `λ` and subtracts it from `μ` in every head. -/
private def scoreVel (a d H : Type) : (H → ℝ) →ₗ[ℝ] (H → HeadParams a d) where
  toFun t i := (0, 0, t i, 0, -t i)
  map_add' t t' := by
    funext i
    simp [add_comm]
  map_smul' c t := by
    funext i
    simp

omit [Fintype φ] in
/-- This move keeps the outputs of a head. -/
private theorem gatHead_add (p : HeadParams a d) (t : ℝ) (G : Graph φ) (s : Fin G.n → a → ℝ) :
    gatHead (p + (0, 0, t, 0, -t)) G s = gatHead p G s := by
  obtain ⟨W, l, lam, r, mu⟩ := p
  have h : ∀ x y : ℝ, x + (lam + t) + (y + (mu + -t)) = x + lam + (y + mu) := fun x y => by ring
  funext v
  simp only [gatHead, add_zero, h]

open Classical in
/-- Changes of the last biases that add up to zero. They are free in all heads except `j₀`. -/
private noncomputable def balance (κ : Type) (j₀ : H') :
    ({j : H' // j ≠ j₀} → κ → ℝ) →ₗ[ℝ] (H' → κ → ℝ) where
  toFun c j k := if h : j ≠ j₀ then c ⟨j, h⟩ k else -∑ i, c i k
  map_add' c c' := by
    funext j k
    by_cases h : j = j₀ <;> simp [h, Finset.sum_add_distrib, add_comm]
  map_smul' t c := by
    funext j k
    by_cases h : j = j₀ <;> simp [h, Finset.mul_sum]

omit [Fintype κ] in
/-- These changes add up to zero. -/
private theorem sum_balance (j₀ : H') (c : {j : H' // j ≠ j₀} → κ → ℝ) (k : κ) :
    ∑ j, balance κ j₀ c j k = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀]
  have h : ∀ i : {j : H' // j ≠ j₀}, balance κ j₀ c i k = c i k := fun i => by
    simp [balance, i.2]
  simp only [h]
  simp [balance]

/-- The moves of GAT: a number for every head, one for every output of the second layer, and changes
of the last biases in all heads except `j₀`. -/
private abbrev GatMoves (d H H' κ : Type) (j₀ : H') : Type :=
  (H → ℝ) × (H → ℝ) × (H' → ℝ) × (H → d → ℝ) × ({j : H' // j ≠ j₀} → κ → ℝ)

/-- The velocities of the moves. -/
private noncomputable def gatVel (φ : Type) (j₀ : H') :
    GatMoves d H H' κ j₀ →ₗ[ℝ] GatParams φ d H H' κ where
  toFun v := ((scoreVel φ d H v.1, 0),
    (scoreVel (H × d) d H v.2.1, v.2.2.2.1, 0, fun i => -v.2.2.2.1 i.1 i.2),
    (scoreVel (H × d) κ H' v.2.2.1, balance κ j₀ v.2.2.2.2))
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, add_zero, Pi.add_apply,
      neg_add]
    rfl
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, smul_zero, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, ← mul_neg]
    rfl

/-- The moves keep all outputs. -/
private theorem gat_add_gatVel (j₀ : H') (θ : GatParams φ d H H' κ) (v : GatMoves d H H' κ j₀) :
    gat (θ + gatVel φ j₀ v) = gat θ := by
  obtain ⟨⟨h₁, b₁⟩, ⟨h₂, b₂, U, u⟩, ⟨h₃, b₃⟩⟩ := θ
  have h1 : ∀ (i : H) G s, gatHead (h₁ i + scoreVel φ d H v.1 i) G s = gatHead (h₁ i) G s :=
    fun i => gatHead_add _ _ (φ := φ)
  have h2 : ∀ (i : H) G s, gatHead (h₂ i + scoreVel _ d H v.2.1 i) G s = gatHead (h₂ i) G s :=
    fun i => gatHead_add _ _ (φ := φ)
  have h3 : ∀ (i : H') G s, gatHead (h₃ i + scoreVel _ κ H' v.2.2.1 i) G s = gatHead (h₃ i) G s :=
    fun i => gatHead_add _ _ (φ := φ)
  have hb : ∀ x y z w c : ℝ, x + (y + c) + (z + (w + -c)) = x + y + (z + w) := by
    intros
    ring
  funext G k
  simp only [gat, gatVel, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply,
    add_zero, h1, h2, h3, hb]
  simp only [Finset.sum_add_distrib, sum_balance, add_zero]

omit [Fintype φ] [Fintype d] [Fintype H] [Fintype κ] in
/-- Different moves have different velocities. -/
private theorem gatVel_injective (j₀ : H') :
    Function.Injective (gatVel φ j₀ : GatMoves d H H' κ j₀ →ₗ[ℝ] GatParams φ d H H' κ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  simp only [gatVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
  obtain ⟨⟨h1, -⟩, ⟨h2, h4, -⟩, h3, h5⟩ := h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext h4 ?_)))
  · exact funext fun i => congrArg (fun q => q.2.2.1) (congrFun h1 i)
  · exact funext fun i => congrArg (fun q => q.2.2.1) (congrFun h2 i)
  · exact funext fun i => congrArg (fun q => q.2.2.1) (congrFun h3 i)
  · funext j k
    simpa [balance, j.2] using congrFun (congrFun h5 j) k

/-! ### The theorem -/

/-- **Theorem 1 for GAT:** for all weights at least `2 H + H' + H d + (H' - 1) C` parameters are
redundant. -/
theorem funDim_gat [Nonempty H'] (θ : GatParams φ d H H' κ) :
    funDim gat θ + (2 * Fintype.card H + Fintype.card H' + Fintype.card H * Fintype.card d
      + (Fintype.card H' - 1) * Fintype.card κ) ≤ Module.finrank ℝ (GatParams φ d H H' κ) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty H'›
  have h := funDim_add_le_of_injective (F := gat) (θ := θ) _ (gatVel_injective j₀) fun v =>
    mem_invisible_of_line fun t x => by rw [← map_smul, gat_add_gatVel]
  refine le_trans (le_of_eq ?_) h
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Fintype.card_subtype_compl]
  ring

/-- GAT for protein graphs has `2,901,150` parameters, and at least `1,643` of them are redundant.
-/
theorem gat_proteins (θ : GatParams (Fin 50) (Fin 256) (Fin 4) (Fin 6) (Fin 121)) :
    Module.finrank ℝ (GatParams (Fin 50) (Fin 256) (Fin 4) (Fin 6) (Fin 121)) = 2901150 ∧
      1643 ≤ redundant gat θ := by
  have h0 : Module.finrank ℝ (GatParams (Fin 50) (Fin 256) (Fin 4) (Fin 6) (Fin 121))
      = 2901150 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  have h := funDim_gat θ
  simp only [Fintype.card_fin] at h
  exact ⟨h0, by rw [redundant]; omega⟩

end GraphNets
