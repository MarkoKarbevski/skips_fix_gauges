import GraphNets.General.Coordinates
import GraphNets.General.Differences
import GraphNets.General.Graphs
import GraphNets.General.LayerNorm
import GraphNets.General.Volume

/-!
# Theorem 2 for NEXUS

Paper, Appendix C: "The `F = 378` features of a product are `u B + κ` with `k = 198` free numbers
`u`. This is an R-GCN with `R = 4` types of edges. From `s_v = x_v A + a` it computes twice
`s_v ← GELU(LN(∑_r s̄_{r,v} W_r + s_v W + s_v W' + b) ∘ γ + β)`, where `s̄_{r,v}` is the mean over
the neighbors of type `r`, and `W'` belongs to the edge from `v` to itself. All states have `d =
256` numbers. The output is `GELU(LN(s_v U + u) ∘ γ' + β') R + r`."

The theorem uses nothing about GELU, so it is stated for an arbitrary activation `g`.

* `nexus`: this network, as a function of the free numbers `u`.
* `ae_funDim_nexus`: a lower bound for the number of redundant parameters, for almost all weights.
* `nexus_numbers`: `303,845` of `901,633` for the sizes of the public code.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {k φ ρ d ω : Type} [Fintype k] [Fintype φ] [Fintype ρ] [Fintype d] [Fintype ω]

/-- **A graph of products** with edges of the types `ρ`, the free numbers of the features of every
product, and the product whose output is asked for. -/
structure ProductGraph (k ρ : Type) where
  n : ℕ
  neighbors : ρ → Fin n → Finset (Fin n)
  free : Fin n → k → ℝ
  node : Fin n

/-- The parameters of a layer: the matrices `W_r`, `W` and `W'`, and `(b, γ, β)`. -/
abbrev NexusLayer (ρ d : Type) : Type :=
  (ρ → d → d → ℝ) × (d → d → ℝ) × (d → d → ℝ) × ((d → ℝ) × (d → ℝ) × (d → ℝ))

/-- **A layer of NEXUS.** -/
noncomputable def nexusLayer (g : ℝ → ℝ) (δ : ℝ) (θ : NexusLayer ρ d) (G : ProductGraph k ρ)
    (s : Fin G.n → d → ℝ) : Fin G.n → d → ℝ :=
  let (Wr, W, W', (b, γ, β)) := θ
  fun v i => g (layerNorm δ (∑ r, average (G.neighbors r v) s ᵥ* of (Wr r) + s v ᵥ* of W
    + s v ᵥ* of W' + b) i * γ i + β i)

/-- The parameters of NEXUS: `(A, a)`, the two layers, and `(U, u, γ', β', R, r)`. -/
abbrev NexusParams (φ ρ d ω : Type) : Type :=
  ((φ → d → ℝ) × (d → ℝ)) × (NexusLayer ρ d × NexusLayer ρ d) ×
    ((d → ω → ℝ) × (ω → ℝ) × (ω → ℝ) × (ω → ℝ) × (ω → ℝ) × ℝ)

/-- **NEXUS** on data whose features are `u B + κ`. -/
noncomputable def nexus (B : k → φ → ℝ) (κ : φ → ℝ) (g : ℝ → ℝ) (δ : ℝ) (θ : NexusParams φ ρ d ω)
    (G : ProductGraph k ρ) : ℝ :=
  let ((A, a), (L₁, L₂), (U, u, γ, β, R, r)) := θ
  let s := nexusLayer g δ L₂ G (nexusLayer g δ L₁ G fun v => (G.free v ᵥ* of B + κ) ᵥ* of A + a)
  (fun i => g (layerNorm δ (s G.node ᵥ* of U + u) i * γ i + β i)) ⬝ᵥ R + r

/-! ### The numbers that determine the outputs -/

/-- The matrix `Z`: the first states are `[u, 1] Z`. The index `none` belongs to the entry `1`. -/
private def firstRows (B : k → φ → ℝ) (κ : φ → ℝ) (A : φ → d → ℝ) (a : d → ℝ) :
    Matrix (Option k) d ℝ :=
  of fun o => o.elim (κ ᵥ* of A + a) fun i => B i ᵥ* of A

/-- The bias as a row of the matrix that reads `[u, 1]`. -/
private def biasRow (b : d → ℝ) : Matrix (Option k) d ℝ := of fun o => o.elim b 0

/-- The row `[u, 1]` of a product. -/
private def withOne (u : k → ℝ) : Option k → ℝ := fun o => o.elim 1 u

/-- What a layer computes in front of its normalization. -/
private noncomputable def nexusSum (θ : NexusLayer ρ d) (G : ProductGraph k ρ)
    (s : Fin G.n → d → ℝ) (v : Fin G.n) : d → ℝ :=
  ∑ r, average (G.neighbors r v) s ᵥ* of (θ.1 r) + s v ᵥ* of θ.2.1 + s v ᵥ* of θ.2.2.1 + θ.2.2.2.1

/-- The numbers that determine the outputs. Layer 1 only uses the products of `Z` with its matrices,
and every layer normalization only uses differences of the entries in front of it. -/
private abbrev NexusNumbers (k ρ d ω : Type) (j₀ : d) (o₀ : ω) : Type :=
  ((ρ → Option k → {j // j ≠ j₀} → ℝ) × (Option k → {j // j ≠ j₀} → ℝ) × (d → ℝ) × (d → ℝ)) ×
    ((ρ → d → {j // j ≠ j₀} → ℝ) × (d → {j // j ≠ j₀} → ℝ) × ({j // j ≠ j₀} → ℝ) × (d → ℝ) ×
      (d → ℝ)) ×
    ((d → {o // o ≠ o₀} → ℝ) × ({o // o ≠ o₀} → ℝ) × (ω → ℝ) × (ω → ℝ) × (ω → ℝ) × ℝ)

section
variable [DecidableEq d] [DecidableEq ω]

/-- These numbers as functions of the parameters. -/
private def nexusNumbers (B : k → φ → ℝ) (κ : φ → ℝ) (j₀ : d) (o₀ : ω)
    (θ : NexusParams φ ρ d ω) : NexusNumbers k ρ d ω j₀ o₀ :=
  let ((A, a), ((Wr, W, W', (b, γ, β)), (Vr, V, V', (b', γ', β'))), (U, u, c, e, R, r)) := θ
  let Z := firstRows B κ A a
  ((fun r i j => (Z * of (Wr r) * diffs j₀) i j,
      fun i j => ((Z * (of W + of W') + biasRow (k := k) b) * diffs j₀) i j, γ, β),
    (fun r i j => (of (Vr r) * diffs j₀) i j, fun i j => ((of V + of V') * diffs j₀) i j,
      b' ᵥ* diffs j₀, γ', β'),
    (fun i j => (of U * diffs o₀) i j, u ᵥ* diffs o₀, c, e, R, r))

omit [Fintype k] in
/-- The differences in front of the normalization of a layer. -/
private theorem nexusSum_diffs (j₀ : d) (θ : NexusLayer ρ d) (G : ProductGraph k ρ)
    (s : Fin G.n → d → ℝ) (v : Fin G.n) : nexusSum θ G s v ᵥ* diffs j₀
      = ∑ r, average (G.neighbors r v) s ᵥ* (of (θ.1 r) * diffs j₀)
        + s v ᵥ* ((of θ.2.1 + of θ.2.2.1) * diffs j₀) + θ.2.2.2.1 ᵥ* diffs j₀ := by
  simp only [nexusSum, add_vecMul, sum_vecMul, vecMul_vecMul, Matrix.add_mul, vecMul_add]
  rw [add_assoc (∑ _, _)]

/-- The differences in front of the normalization of layer 1, which reads the states `[u, 1] Z`. -/
private theorem nexusSum_diffs_first (j₀ : d) (θ : NexusLayer ρ d) (G : ProductGraph k ρ)
    (Z : Matrix (Option k) d ℝ) (v : Fin G.n) :
    nexusSum θ G (fun w => withOne (G.free w) ᵥ* Z) v ᵥ* diffs j₀
      = ∑ r, average (G.neighbors r v) (fun w => withOne (G.free w))
          ᵥ* (Z * of (θ.1 r) * diffs j₀)
        + withOne (G.free v) ᵥ* ((Z * (of θ.2.1 + of θ.2.2.1) + biasRow θ.2.2.2.1) * diffs j₀) := by
  have h1 : ∀ N : Finset (Fin G.n), average N (fun w => withOne (G.free w) ᵥ* Z)
      = average N (fun w => withOne (G.free w)) ᵥ* Z := fun N => by
    simp only [average, smul_vecMul, sum_vecMul]
  have h2 : withOne (G.free v) ᵥ* biasRow θ.2.2.2.1 = θ.2.2.2.1 := by
    funext j
    simp [withOne, biasRow, vecMul, dotProduct, Fintype.sum_option]
  rw [nexusSum_diffs]
  simp only [h1, Matrix.add_mul, Matrix.mul_add, vecMul_add, vecMul_vecMul, Matrix.mul_assoc]
  rw [← vecMul_vecMul _ (biasRow _), h2, add_assoc, add_assoc]

omit [Fintype k] in
/-- Two layers with the same gains and offsets, and the same differences in front of the
normalization, have the same outputs. -/
private theorem nexusLayer_congr (g : ℝ → ℝ) (δ : ℝ) (j₀ : d) {θ θ' : NexusLayer ρ d}
    {G : ProductGraph k ρ} {s s' : Fin G.n → d → ℝ} (hγ : θ.2.2.2.2.1 = θ'.2.2.2.2.1)
    (hβ : θ.2.2.2.2.2 = θ'.2.2.2.2.2)
    (h : ∀ v, nexusSum θ G s v ᵥ* diffs j₀ = nexusSum θ' G s' v ᵥ* diffs j₀) :
    nexusLayer g δ θ G s = nexusLayer g δ θ' G s' := by
  funext v i
  change g (layerNorm δ (nexusSum θ G s v) i * θ.2.2.2.2.1 i + θ.2.2.2.2.2 i)
    = g (layerNorm δ (nexusSum θ' G s' v) i * θ'.2.2.2.2.1 i + θ'.2.2.2.2.2 i)
  rw [layerNorm_eq_of_diffs δ j₀ (h v), hγ, hβ]

/-- **The numbers determine the outputs.** -/
private theorem nexus_eq_of_numbers (B : k → φ → ℝ) (κ : φ → ℝ) (g : ℝ → ℝ) (δ : ℝ) (j₀ : d)
    (o₀ : ω) {θ θ' : NexusParams φ ρ d ω}
    (h : nexusNumbers B κ j₀ o₀ θ = nexusNumbers B κ j₀ o₀ θ') :
    nexus B κ g δ θ = nexus B κ g δ θ' := by
  obtain ⟨⟨A, a⟩, ⟨L₁, L₂⟩, U, u, c, e, R, r⟩ := θ
  obtain ⟨⟨A', a'⟩, ⟨L₁', L₂'⟩, U', u', c', e', R', r'⟩ := θ'
  simp only [nexusNumbers, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9⟩, h10, h11, rfl, rfl, rfl, rfl⟩ := h
  have hs : ∀ (A : φ → d → ℝ) (a : d → ℝ) (u : k → ℝ),
      (u ᵥ* of B + κ) ᵥ* of A + a = withOne u ᵥ* firstRows B κ A a := fun A a u => by
    funext j
    simp [withOne, firstRows, vecMul, dotProduct, Fintype.sum_option, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    ring
  funext G
  have e1 : nexusLayer g δ L₁ G (fun v => (G.free v ᵥ* of B + κ) ᵥ* of A + a)
      = nexusLayer g δ L₁' G fun v => (G.free v ᵥ* of B + κ) ᵥ* of A' + a' := by
    refine nexusLayer_congr g δ j₀ h3 h4 fun v => ?_
    simp only [hs, nexusSum_diffs_first]
    have h1' : ∀ r, firstRows B κ A a * of (L₁.1 r) * diffs j₀
      = firstRows B κ A' a' * of (L₁'.1 r) * diffs j₀ := fun r => congrFun h1 r
    simp only [h1']
    have h2' : (firstRows B κ A a * (of L₁.2.1 + of L₁.2.2.1) + biasRow L₁.2.2.2.1) * diffs j₀
      = (firstRows B κ A' a' * (of L₁'.2.1 + of L₁'.2.2.1) + biasRow L₁'.2.2.2.1) * diffs j₀ := h2
    rw [h2']
  have e2 : ∀ s, nexusLayer g δ L₂ G s = nexusLayer g δ L₂' G s := fun s => by
    refine nexusLayer_congr g δ j₀ h8 h9 fun v => ?_
    have h5' : ∀ r, of (L₂.1 r) * diffs j₀ = of (L₂'.1 r) * diffs j₀ := fun r => congrFun h5 r
    have h6' : (of L₂.2.1 + of L₂.2.2.1) * diffs j₀ = (of L₂'.2.1 + of L₂'.2.2.1) * diffs j₀ := h6
    simp only [nexusSum_diffs, h5', h6', h7]
  have e3 : ∀ s : d → ℝ, layerNorm δ (s ᵥ* of U + u) = layerNorm δ (s ᵥ* of U' + u') := fun s => by
    refine layerNorm_eq_of_diffs δ o₀ ?_
    have h10' : of U * diffs o₀ = of U' * diffs o₀ := h10
    rw [add_vecMul, add_vecMul, vecMul_vecMul, vecMul_vecMul, h10', h11]
  simp only [nexus, e1, e2, e3]

/-- The numbers are smooth functions of the parameters. -/
private theorem contDiff_nexusNumbers (B : k → φ → ℝ) (κ : φ → ℝ) (j₀ : d) (o₀ : ω) :
    ContDiff ℝ 1 (nexusNumbers (ρ := ρ) B κ j₀ o₀) := by
  have hZ : ∀ o j, ContDiff ℝ 1
      fun θ : NexusParams φ ρ d ω => firstRows B κ θ.1.1 θ.1.2 o j := fun o j => by
    rcases o with _ | i <;>
    · simp only [firstRows, of_apply, Option.elim, Pi.add_apply, vecMul, dotProduct]
      fun_prop
  have hb : ∀ (o : Option k) j, ContDiff ℝ 1
      fun θ : NexusParams φ ρ d ω => biasRow θ.2.1.1.2.2.2.1 o j := fun o j => by
    rcases o with _ | i <;>
    · simp only [biasRow, of_apply, Option.elim, Pi.zero_apply]
      fun_prop
  have hj : ContDiff ℝ 1 fun y : d → ℝ => y ᵥ* diffs j₀ :=
    (LinearMap.toContinuousLinearMap (diffs j₀).vecMulLinear).contDiff
  have ho : ContDiff ℝ 1 fun y : ω → ℝ => y ᵥ* diffs o₀ :=
    (LinearMap.toContinuousLinearMap (diffs o₀).vecMulLinear).contDiff
  unfold nexusNumbers
  simp only [Matrix.mul_apply, Matrix.add_apply, of_apply]
  fun_prop

omit [Fintype ρ] in
/-- If the rows of `Z` are linearly independent, so that `Z N = 1` for some `N`, the numbers can be
changed freely: for every `β` there is a direction in which they change at the rate `β`. -/
private theorem exists_direction (B : k → φ → ℝ) (κ : φ → ℝ) (j₀ : d) (o₀ : ω) [DecidableEq k]
    {θ : NexusParams φ ρ d ω} {N : Matrix d (Option k) ℝ}
    (hN : firstRows B κ θ.1.1 θ.1.2 * N = 1) (β : NexusNumbers k ρ d ω j₀ o₀) :
    ∃ η, ∀ t : ℝ, nexusNumbers B κ j₀ o₀ (θ + t • η) = nexusNumbers B κ j₀ o₀ θ + t • β := by
  obtain ⟨⟨Y, Y', γ, e⟩, ⟨V, V', v, γ', e'⟩, T, u, c⟩ := β
  obtain ⟨⟨A, a⟩, ⟨⟨W, W₁, W₂, b, _⟩, ⟨W', W₁', W₂', b', _⟩⟩, U, u', _⟩ := θ
  refine ⟨((0, 0), ((fun r i j => (N * of (Y r) * undiffs j₀) i j,
      fun i j => (N * of Y' * undiffs j₀) i j, 0, 0, γ, e),
    (fun r i j => (of (V r) * undiffs j₀) i j, fun i j => (of V' * undiffs j₀) i j, 0,
      v ᵥ* undiffs j₀, γ', e')), fun i j => (of T * undiffs o₀) i j, u ᵥ* undiffs o₀, c),
    fun t => ?_⟩
  have h1 : ∀ {m b : Type} [Fintype b] [DecidableEq b] (i₀ : b) (W : Matrix m b ℝ)
      (Y : Matrix m {j // j ≠ i₀} ℝ), (W + t • (Y * undiffs i₀)) * diffs i₀
        = W * diffs i₀ + t • Y := fun {m b} _ _ i₀ W Y => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, undiffs_mul_diffs, Matrix.mul_one]
  have h2 : ∀ (W : Matrix d d ℝ) (Y : Matrix (Option k) {j // j ≠ j₀} ℝ),
      firstRows B κ A a * (W + t • (N * Y * undiffs j₀))
        = firstRows B κ A a * W + t • (Y * undiffs j₀) := fun W Y => by
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hN, Matrix.one_mul]
  have h3 : ∀ {b : Type} [Fintype b] [DecidableEq b] (i₀ : b) (w : b → ℝ)
      (y : {j // j ≠ i₀} → ℝ), (w + t • (y ᵥ* undiffs i₀)) ᵥ* diffs i₀
        = w ᵥ* diffs i₀ + t • y := fun {b} _ _ i₀ w y => by
    rw [add_vecMul, smul_vecMul, vecMul_vecMul, undiffs_mul_diffs, vecMul_one]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  refine congrArg₂ Prod.mk (congrArg₂ Prod.mk (funext fun r => ?_) (congrArg₂ Prod.mk ?_ rfl))
    (congrArg₂ Prod.mk (congrArg₂ Prod.mk (funext fun r => h1 j₀ (of (W' r)) (of (V r)))
      (congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk (h3 j₀ b' v) rfl)))
      (congrArg₂ Prod.mk (h1 o₀ (of U) (of T)) (congrArg₂ Prod.mk (h3 o₀ u' u) rfl)))
  · exact (congrArg (· * diffs j₀) (h2 (of (W r)) (of (Y r)))).trans (h1 j₀ _ _)
  · refine Eq.trans ?_ (h1 j₀ (firstRows B κ A a * (of W₁ + of W₂) + biasRow b) (of Y'))
    refine congrArg (fun M : Matrix (Option k) d ℝ => M * diffs j₀) ?_
    have h4 := h2 (of W₁ + of W₂) (of Y')
    rw [add_right_comm] at h4 ⊢
    exact congrArg (· + biasRow b) h4
  · refine Eq.trans ?_ (h1 j₀ (of W₁' + of W₂') (of V'))
    exact congrArg (fun M : Matrix d d ℝ => M * diffs j₀) (add_right_comm _ _ _)

omit [DecidableEq ω] in
/-- For almost all weights the `k + 1` rows of `Z` are linearly independent. -/
private theorem ae_exists_right_inverse [DecidableEq k] (B : k → φ → ℝ) (κ : φ → ℝ)
    (hB : LinearIndependent ℝ B) (hk : Fintype.card k + 1 ≤ Fintype.card d) :
    ∀ᵐ θ : NexusParams φ ρ d ω, ∃ N : Matrix d (Option k) ℝ,
      firstRows B κ θ.1.1 θ.1.2 * N = 1 := by
  obtain ⟨e⟩ : Nonempty (Option k ↪ d) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_option])
  let L : NexusParams φ ρ d ω →ₗ[ℝ] Matrix (Option k) (Option k) ℝ :=
    { toFun := fun θ => (firstRows B κ θ.1.1 θ.1.2).submatrix id e
      map_add' := fun θ θ' => by
        ext (_ | i) j <;> simp [firstRows, ← of_add_of, vecMul_add, add_add_add_comm]
      map_smul' := fun c θ => by
        ext (_ | i) j <;> simp [firstRows, ← smul_of, vecMul_smul, mul_add] }
  -- weights for which this block of `Z` is the identity
  obtain ⟨C, hC⟩ := mulVec_surjective_iff_exists_right_inverse.1
    (LinearIndependent.mulVec_surjective (M := of B) hB)
  let D : Matrix k d ℝ := of fun i j => if j = e (some i) then 1 else 0
  have hL : L ((C * D, (fun j => if j = e none then 1 else 0) - κ ᵥ* of (C * D)), 0) = 1 := by
    have h1 : of B * (C * D) = D := by rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
    ext (_ | i) j
    · simp [L, firstRows, Matrix.one_apply, eq_comm]
    · refine (congrFun (congrFun h1 i) (e j)).trans ?_
      simp [D, Matrix.one_apply, eq_comm]
  have h := ae_volume_det_ne_zero L (by rw [hL, det_one]; exact one_ne_zero)
  filter_upwards [h] with θ hθ
  refine ⟨(1 : Matrix d d ℝ).submatrix id e * (L θ)⁻¹, ?_⟩
  have h1 : firstRows B κ θ.1.1 θ.1.2 * (1 : Matrix d d ℝ).submatrix id e = L θ := by
    ext o j
    simp [L, Matrix.mul_apply, Matrix.one_apply]
  rw [← Matrix.mul_assoc, h1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hθ)]

end

/-! ### The theorem -/

/-- **Theorem 2 for NEXUS:** a lower bound for the number of redundant parameters, for almost all
weights, if the `k` rows of `B` are linearly independent. The summands belong to the steps 1 to 3 of
the proof in the paper. -/
theorem ae_funDim_nexus [Nonempty d] [Nonempty ω] (B : k → φ → ℝ) (κ : φ → ℝ)
    (hB : LinearIndependent ℝ B) (hk : Fintype.card k + 1 ≤ Fintype.card d) (g : ℝ → ℝ) (δ : ℝ) :
    ∀ᵐ θ : NexusParams φ ρ d ω, funDim (nexus B κ g δ) θ + (2 * Fintype.card d ^ 2
      + ((Fintype.card φ + 1) * Fintype.card d + (Fintype.card ρ + 1)
        * (Fintype.card d - Fintype.card k - 1) * Fintype.card d + Fintype.card d)
      + ((Fintype.card ρ + 1) * (Fintype.card k + 1) + ((Fintype.card ρ + 1) * Fintype.card d + 1)
        + (Fintype.card d + 1)))
        ≤ Module.finrank ℝ (NexusParams φ ρ d ω) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty d›
  obtain ⟨o₀⟩ := ‹Nonempty ω›
  filter_upwards [ae_exists_right_inverse B κ hB hk] with θ ⟨N, hN⟩
  have h := funDim_le_of_determined (contDiff_nexusNumbers B κ j₀ o₀).contDiffAt
    (exists_direction B κ j₀ o₀ hN) fun q hq => nexus_eq_of_numbers B κ g δ j₀ o₀ hq
  refine (Nat.add_le_add_right h _).trans (le_of_eq ?_)
  -- the number of these numbers
  have hω : 0 < Fintype.card ω := Fintype.card_pos_iff.2 ⟨o₀⟩
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hω
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_option, card_ne, hD, hm]
  rw [show Fintype.card k + 1 + D - 1 = Fintype.card k + D by omega,
    show Fintype.card k + 1 + D - Fintype.card k - 1 = D by omega,
    show 0 + m + 1 - 1 = m by omega]
  ring

/-- With the sizes of the public code, `901,633` parameters, of which at least `303,845` are
redundant. -/
theorem nexus_numbers (B : Fin 198 → Fin 378 → ℝ) (κ : Fin 378 → ℝ) (hB : LinearIndependent ℝ B)
    (g : ℝ → ℝ) (δ : ℝ) :
    Module.finrank ℝ (NexusParams (Fin 378) (Fin 4) (Fin 256) (Fin 64)) = 901633 ∧
      ∀ᵐ θ : NexusParams (Fin 378) (Fin 4) (Fin 256) (Fin 64),
        303845 ≤ redundant (nexus B κ g δ) θ := by
  have h : Module.finrank ℝ (NexusParams (Fin 378) (Fin 4) (Fin 256) (Fin 64)) = 901633 := by
    simp [Module.finrank_pi_fintype]
  refine ⟨h, (ae_funDim_nexus B κ hB (by simp) g δ).mono fun θ hθ => ?_⟩
  simp only [h, Fintype.card_fin] at hθ
  rw [redundant, h]
  omega

end GraphNets
